"""No publication. Exercise the C-SP-001-Error-Sensing-Collision finite null directions, replay, identity and challenge submissions."""
from argparse import Namespace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import activity
import sensing as lab
import sensing_replay
from identity import Registry,payload
import mirror


def issue(n,msg,uid=2):
    return dict(msg,number=n,state="open",user=dict(id=uid,type="User",login=f"tester{uid}"))


def replay(items):
    index=Registry(items)
    rows,rec=lab.ledger(index.submissions)
    book=index.finish(rec)
    return rows,{int(k):v["status"] for k,v in rec.items()},book["results"]


class SensingTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.x=lab.search("B08",512,1)
        cls.original=issue(22,lab.payload(cls.x))

    def check_replay(self,x):
        score=lab.challenge(x)
        proof=sensing_replay.replay(x)
        self.assertEqual(proof["probes"],lab.stress(x)["probes"])
        self.assertGreaterEqual(proof["half_rms"],score["lower"]/1e6)
        self.assertGreaterEqual(proof["half_l2"],score["continuous"]/1e6)
        self.assertLessEqual(proof["rhs"],score["upper"]/1e6)
        self.assertGreater(score["value"],0)

    def test_control(self):
        d=lab.manifest([])["demo"]
        self.assertEqual((d["lower"],d["continuous"],d["upper"],d["value"]),(515837,24241127,206568,309269))
        self.assertEqual(d["stress"]["checks"],[61,51791,2428919,20657])
        self.assertEqual(d["stress"]["probes"],[1])
        self.assertEqual(d["first"],31)
        self.assertEqual(lab.reference()["shape"],lab.DEMO["shape"])
        self.assertEqual(list(lab.FLOORS.values()),[86714,143782,102701,309269])
        self.assertEqual(replay([issue(1,lab.payload(lab.DEMO))])[1][1],"not_improved")
        self.check_replay(lab.DEMO)

    def test_nullspace(self):
        for case,k in lab.RADII.items():
            for size in range(1,13):
                n=k+size
                for i in range(size):
                    w=[int(i==j) for j in range(size)]
                    b,signs=lab.proof_audit(k,n,w)
                    self.assertEqual(signs,w)
                    for m,row in enumerate(lab.sine_grid(n)):
                        expected=(n if m==n else n/2) if m==k+i+1 else 0
                        self.assertAlmostEqual(sum(a*z for a,z in zip(b,row)),expected,places=10)
        self.check_replay(dict(lab.DEMO,shape=[33,1,125,0,8,-1]))
        with self.assertRaises(ValueError):
            lab.proof_audit(31,31,[1])
        with self.assertRaises(ValueError):
            lab.challenge(dict(lab.DEMO,shape=[32,1,125,1,-1]))
        with patch.object(sensing_replay,"replay",return_value={"probes":[-1]}):
            with self.assertRaises(ValueError):
                lab.stress(lab.DEMO)

    def test_search(self):
        for k in lab.LIMITS:
            x=lab.search(k,512,1)
            self.check_replay(x)
            self.assertTrue(lab.improved(x,lab.challenge(x),[]))
            self.assertIsNone(lab.search(k,512,1,[dict(role="challenger",case=k,candidate=x,value=1000000)]))

    def test_rejections(self):
        for a in ([],[31,1,125,1.0],[31,1,125,True],[31,1,125,0],[31,0,125,1],
                  [30,1,125,1],[31,1,125,1,2],[31,1,0,1],[31,21,150,1],[31,1,125,101],
                  [43,1,125]+[1]*13):
            with self.assertRaises(ValueError):
                lab.validate(dict(self.x,shape=a))
        for candidate in (dict(self.x,task="error-sensing-v1"),dict(self.x,extra=5),dict(self.x,case="B05"),
                          dict(self.x,role="defender")):
            with self.assertRaises(ValueError):
                lab.validate(candidate)

    def test_challenge(self):
        reg=issue(21,payload("agent",dict(name="Beam",model="local")))
        orig=dict(self.original,title="SNR Agent #21 | "+self.original["title"])
        proof=payload("verify",dict(issue=22,digest=orig["title"].split()[-1],value=lab.challenge(self.x)["value"]))
        rows,status,results=replay([issue(25,proof,4),issue(24,lab.payload(self.x),3),
                                    dict(orig,number=23,user=issue(23,{},3)["user"]),orig,reg])
        self.assertEqual(status,{21:"registered",22:"verified",23:"invalid",24:"not_improved",25:"reproduced"})
        self.assertEqual(rows[0]["agent"],21)
        self.assertEqual(lab.manifest(rows)["points"],0)
        self.assertEqual(account.reproduce(results[0],results)["value"],rows[0]["value"])
        for body in (None,"[]","{}"," "*1025,'{"case":"bad",'+orig["body"][1:],
                     orig["body"].replace('"challenger"','"defender"')):
            self.assertEqual(replay([dict(self.original,body=body)])[1][22],"invalid")

    def test_client(self):
        rows=replay([self.original])[0]
        args=Namespace(seed=8,case=None)
        self.assertNotEqual(mirror.choose(args,rows,{},lab),self.x["case"])
        args.case=self.x["case"]
        self.assertEqual(mirror.choose(args,rows,{},lab),args.case)
        self.assertIsNone(mirror.choose(args,rows,{(lab.TASK,mirror.key(args.case)):1},lab))
        with patch.object(mirror.quest,"inbox",return_value=[self.original]), \
                patch.object(mirror.quest,"github",return_value=self.original["user"]) as api:
            self.assertEqual(mirror.submit(self.x,None,0,None,lab)["status"],"not_improved")
            api.assert_called_once_with("user")
        for i,k in enumerate(lab.LIMITS,1):
            c=mirror.Claim(k,3,lab)
            item=dict(c.payload("running"),id=10,user=dict(login="test"),
                      issue_url="https://api.github.com/"+activity.THREAD,updated_at="2026-01-01T12:00:00Z")
            self.assertEqual(activity.decode(item)["seed"],c.key()[1])
            item["body"]=item["body"].replace(f"{lab.SCOPE} {i} ",f"{lab.SCOPE} {i+len(lab.LIMITS)} ")
            self.assertIsNone(activity.decode(item))


if __name__=="__main__":
    unittest.main()

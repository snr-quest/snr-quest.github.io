"""No publication. Exercise the SP-001 finite null directions, replay, identity and paired submissions."""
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
        cls.parent=replay([cls.original])[0][0]
        cls.y=lab.defense(cls.parent)
        cls.reply=issue(23,lab.payload(cls.y),3)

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

    def test_pair(self):
        reg=issue(21,payload("agent",dict(name="Beam",model="local")))
        orig=dict(self.original,title="SNR Agent #21 | "+self.original["title"])
        proof=payload("verify",dict(issue=23,digest=self.reply["title"].split()[-1],
                                    value=lab.stress(self.x)["value"]))
        items=[reg,orig,self.reply,issue(24,lab.payload(self.y),4),issue(25,lab.payload(self.x),5),
               issue(26,proof,4)]
        rows,status,results=replay(items[::-1])
        self.assertEqual(status,{21:"registered",22:"verified",23:"verified",24:"duplicate",
                                 25:"not_improved",26:"reproduced"})
        self.assertEqual(rows[0]["agent"],21)
        self.assertEqual(lab.pending(rows),[])
        self.assertEqual(lab.manifest(rows)["points"],0)
        self.assertEqual(rows[1]["value"],rows[0]["first"])
        for record in results:
            self.assertEqual(account.reproduce(record,results)["value"],record["value"])

    def test_rejections(self):
        for a in ([],[31,1,125,1.0],[31,1,125,True],[31,1,125,0],[31,0,125,1],
                  [30,1,125,1],[31,1,125,1,2],[31,1,0,1],[31,21,150,1],[31,1,125,101],
                  [43,1,125]+[1]*13):
            with self.assertRaises(ValueError):
                lab.validate(dict(self.x,shape=a))
        for candidate in (dict(self.x,task="error-sensing-v1"),dict(self.x,extra=5),dict(self.x,case="B05"),
                          dict(self.y,issue=True),dict(self.y,checks=[1]*3),dict(self.y,probes=[True])):
            with self.assertRaises(ValueError):
                lab.validate(candidate)
        for msg,expected in [(dict(self.y,checks=[1]*4),"invalid"),(dict(self.y,probes=[0]),"invalid"),
                             (dict(self.y,digest="0"*20),"stale"),(dict(self.y,case="B04"),"stale")]:
            self.assertEqual(replay([self.original,issue(23,lab.payload(msg),3)])[1][23],expected)
        repeated=self.original["body"].replace("{",'{"case":"B08",')
        self.assertEqual(replay([dict(self.original,body=repeated)])[1][22],"invalid")
        changed=issue(22,lab.payload(dict(self.x,shape=[31,1,40,1])))
        self.assertEqual(replay([changed,self.reply])[1][23],"stale")
        self.assertEqual(replay([dict(self.original,state="closed"),self.reply])[1][23],"stale")
        self.assertEqual(replay([self.original,dict(self.reply,user=self.original["user"])])[1][23],"self_review")
        self.assertEqual(replay([self.original,dict(self.reply,body=" "*1025)])[1][23],"invalid")

    def test_client(self):
        args=Namespace(role="auto",issue=None,seed=8,case=None)
        self.assertEqual(mirror.choose(args,[self.parent],3,{},lab)[0],"defender")
        self.assertEqual(mirror.choose(args,[self.parent],2,{},lab)[0],"challenger")
        with patch.object(mirror.quest,"inbox",return_value=[self.original]), \
                patch.object(mirror.quest,"github",return_value=self.original["user"]) as api:
            self.assertEqual(mirror.submit(self.y,None,0,None,lab)["status"],"self_review")
            api.assert_called_once_with("user")
        for role in ("challenger","defender"):
            for k in lab.LIMITS:
                c=mirror.Claim(role,k,5,lab)
                item=dict(c.payload("running"),id=10,user=dict(login="test"),
                          issue_url="https://api.github.com/"+activity.THREAD,updated_at="2026-01-01T12:00:00Z")
                self.assertEqual(activity.decode(item)["seed"],c.key()[1])


if __name__=="__main__":
    unittest.main()

"""No publication. Exercise the SP-001 quantization, replay, identity and paired submissions."""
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
        result=lab.challenge(x)
        other=sensing_replay.replay(x)
        self.assertEqual(result["codes"],other["codes"])
        self.assertEqual(result["codes"],result["codes"][::-1])
        self.assertEqual(other["splits"],lab.stress(x)["splits"])
        self.assertGreaterEqual(other["half_rms"],result["lower"]/1e6)
        self.assertLessEqual(other["rhs"],result["upper"]/1e6)
        self.assertGreater(result["value"],0)

    def test_control(self):
        d=lab.manifest([])["demo"]
        self.assertEqual((d["lower"],d["upper"],d["value"]),(264320,108501,155819))
        self.assertEqual(d["codes"],[8,7,7]*20+[8])
        self.assertEqual(d["stress"]["splits"],[0]*4+[40]*6+[-1,-1])
        self.assertEqual(list(lab.FLOORS.values()),[155819,237194,0,0])
        self.assertEqual(replay([issue(1,lab.payload(lab.DEMO))])[1][1],"not_improved")
        self.check_replay(lab.DEMO)
        self.check_replay(dict(lab.DEMO,case="B06",tones=[966,-1243,2,1000,288,98]))

    def test_search(self):
        for k in lab.LIMITS:
            x=lab.search(k,512,1)
            self.check_replay(x)
            self.assertTrue(lab.improved(x,lab.challenge(x),[]))
            self.assertIsNone(lab.search(k,512,1,[dict(role="challenger",case=k,candidate=x,value=1000000)]))

    def test_edges(self):
        self.assertEqual(lab.codes([-.059,.059,-.001,.001],4,60000),[0,15,7,8])
        for v in (0.,1e-11,.0075,-.0075,-.06,.06,.06-1e-11,.061):
            self.assertIsNone(lab.codes([v],4,60000))
        for x in (dict(lab.DEMO,case="B09"),dict(lab.DEMO,tones=[1000,0,100]),
                  dict(lab.DEMO,tones=[800,225,100])):
            with self.assertRaises(ValueError):
                lab.challenge(x)

    def test_pair(self):
        reg=issue(21,payload("agent",dict(name="Beam",model="local")))
        orig=dict(self.original,title="SNR Agent #21 | "+self.original["title"])
        proof=payload("verify",dict(issue=23,digest=self.reply["title"].split()[-1],
                                    value=max(self.y["splits"])))
        items=[reg,orig,self.reply,issue(24,lab.payload(self.y),4),issue(25,lab.payload(self.x),5),
               issue(26,proof,4)]
        rows,status,results=replay(items[::-1])
        self.assertEqual(status,{21:"registered",22:"verified",23:"verified",24:"duplicate",
                                 25:"not_improved",26:"reproduced"})
        self.assertEqual(rows[0]["agent"],21)
        self.assertEqual(lab.pending(rows),[])
        self.assertEqual(lab.manifest(rows)["points"],0)
        self.assertEqual(rows[1]["codes"],rows[0]["codes"])
        for record in results:
            self.assertEqual(account.reproduce(record,results)["value"],record["value"])

    def test_rejections(self):
        for a in ([],[1000,225,100.0],[1000,0,True],[1000,10,99],[799,0,100],[1201,0,100],
                  [1000,1801,100],[1000,-1800,100],[900,0,50,902,0,50],[900,0,0,910,0,100],
                  [900,0,20]*5,[1000,0,20,900,0,80]):
            with self.assertRaises(ValueError):
                lab.validate(dict(self.x,tones=a))
        for candidate in (dict(self.x,extra=5),dict(self.x,case="B05"),dict(self.y,issue=True),
                          dict(self.y,codes=[1]*60),dict(self.y,splits=[True]*12)):
            with self.assertRaises(ValueError):
                lab.validate(candidate)
        for msg,expected in [(dict(self.y,codes=[1]*61),"invalid"),(dict(self.y,splits=[-1]*12),"invalid"),
                             (dict(self.y,digest="0"*20),"stale"),(dict(self.y,case="B04"),"stale")]:
            self.assertEqual(replay([self.original,issue(23,lab.payload(msg),3)])[1][23],expected)
        repeated=self.original["body"].replace("{",'{"case":"B08",')
        self.assertEqual(replay([dict(self.original,body=repeated)])[1][22],"invalid")
        changed=issue(22,lab.payload(dict(self.x,tones=[1000,100,100])))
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

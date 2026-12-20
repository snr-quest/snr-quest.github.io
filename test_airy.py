"""No publication. Exercise the MA-008 board, client and frozen intervals."""
from argparse import Namespace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import activity
import airy as lab
from identity import Registry,payload
import mirror


def issue(n,msg,uid=2):
    return dict(msg,number=n,state="open",user=dict(id=uid,type="User",login=f"tester{uid}"))


def replay(items):
    index=Registry(items)
    rows,rec=lab.ledger(index.submissions)
    book=index.finish(rec)
    return rows,{int(k):v["status"] for k,v in rec.items()},book["results"]


class AiryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.x=lab.search("H80",128,5)
        cls.original=issue(22,lab.payload(cls.x))
        cls.parent=replay([cls.original])[0][0]
        cls.y=lab.defense(cls.parent)
        cls.reply=issue(23,lab.payload(cls.y),3)

    def test_data(self):
        self.assertEqual(len(lab.ROWS),91)
        self.assertEqual([r["index"] for r in lab.ROWS],list(range(1100,2001,10)))
        self.assertEqual(lab.OFFSETS,[-40,-20,0,20,40])
        for r in lab.ROWS:
            self.assertGreaterEqual(r["upper_milli"],lab.MIN_UPPER)
            for m in r["masks"]:
                self.assertEqual((len(m["q"]),len(m["d"])),(36,8))
                self.assertTrue(0<m["visible"]<128)
            for k in ("airy","focus","curved","full"):
                self.assertTrue(0<r[k]<=1000000)
        self.assertEqual([r["count"] for r in lab.CONTROLS.values()],[79,69,53,23])
        self.assertEqual(lab.challenge(lab.DEMO),dict(first=38,last=90,count=53,value=801969))
        s=lab.stress(lab.DEMO)
        self.assertEqual((s["count"],s["shift"],s["value"]),(24,40,765072))
        self.assertEqual(replay([issue(1,lab.payload(lab.DEMO))])[1][1],"not_improved")

    def test_search(self):
        for k in lab.LIMITS:
            x=lab.search(k,128,5)
            r=lab.challenge(x)
            self.assertTrue(lab.improved(x,r,[]))
            self.assertEqual(r["last"]-r["first"]+1,r["count"])
            self.assertEqual(r["value"],min(lab.profile(x["amps"])[r["first"]:r["last"]+1]))
        self.assertEqual(lab.longest([1,1,0,2,3,0,2,2],1),dict(count=2,first=3,last=4,value=2))
        self.assertEqual(lab.longest([3,2,1,1],4)["count"],0)

    def test_pair(self):
        reg=issue(21,payload("agent",dict(name="Beam",model="local")))
        orig=dict(self.original,title="SNR Agent #21 | "+self.original["title"])
        proof=payload("verify",dict(issue=23,digest=self.reply["title"].split()[-1],
                                    value=min(self.y["corrected"])))
        items=[reg,orig,self.reply,issue(24,lab.payload(self.y),4),issue(25,lab.payload(self.x),5),
               issue(26,proof,4)]
        rows,status,results=replay(items[::-1])
        self.assertEqual(status,{21:"registered",22:"verified",23:"verified",24:"duplicate",
                                 25:"not_improved",26:"reproduced"})
        self.assertEqual(rows[0]["agent"],21)
        self.assertEqual(lab.pending(rows),[])
        self.assertEqual(lab.manifest(rows)["points"],0)
        self.assertEqual(len(rows[1]["corrected"]),rows[0]["count"])
        for record in results:
            self.assertEqual(account.reproduce(record,results)["value"],record["value"])

    def test_rejections(self):
        for candidate in (dict(self.x,amps=[2]*8),dict(self.x,amps=[1]*7+[True]),dict(self.x,extra=5),
                          dict(self.x,amps=[1]*7+[17]),dict(self.y,shift=1),dict(self.y,issue=True)):
            with self.assertRaises(ValueError):
                lab.validate(candidate)
        for msg,expected in [(dict(self.y,corrected=[1]*5),"invalid"),(dict(self.y,digest="0"*20),"stale"),
                             (dict(self.y,case="H83"),"stale")]:
            self.assertEqual(replay([self.original,issue(23,lab.payload(msg),3)])[1][23],expected)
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

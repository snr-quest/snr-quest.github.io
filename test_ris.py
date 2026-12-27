"""C-MA-007-RIS-Mirror-Beam. Exercise challenge submission without posting to GitHub."""
from argparse import Namespace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import activity
from identity import Registry, payload
import mirror
import ris as lab


def issue(n,msg,uid=2):
    return dict(msg,number=n,state="open",user=dict(type="User",id=uid,login=f"user{uid}"))


def replay(rows):
    index = Registry(rows)
    records,rec = lab.ledger(index.submissions)
    book = index.finish(rec)
    return records,{int(k):v["status"] for k,v in rec.items()},book["results"]


class TestRIS(unittest.TestCase):
    def setUp(self):
        self.x = dict(lab.DEMO,case="T12",start=302,end=320,left=-360,right=-241)
        self.original=issue(22,lab.payload(self.x))

    def test_reference(self):
        self.assertEqual(lab.GRID,list(range(280,329,2)))
        for name,n in [("sim",282),("meas",140)]:
            d = lab.DATA[name]
            self.assertEqual(len(d["angle_udeg"]),n)
            self.assertEqual([len(row) for row in d["mdB"]],[n]*25)
            self.assertGreater(lab.contrast(name,-350,-250)[14],10000)
        r = lab.challenge(lab.DEMO)
        self.assertEqual(r["sim"],[11044,11921,13184,14913,16612])
        self.assertEqual(r["meas"],[4644,6104,5944,8665,9823])
        self.assertEqual(r["value"],177)
        self.assertEqual(lab.stress(lab.DEMO),dict(shift=0,corrected=[5644,7104,6944,9665,10823],
                         rescued=1,count=5,value=5644,state="narrowed"))
        for x in [lab.DEMO,dict(lab.DEMO,end=304,left=-355)]:
            self.assertEqual(replay([issue(1,lab.payload(x))])[1][1],"not_improved")

    def test_search(self):
        for k in lab.LIMITS:
            x = mirror.search(k,96,5)
            self.assertGreater(lab.challenge(x)["value"],0)
            rec = replay([issue(1,lab.payload(x))])[0]
            self.assertEqual(len(rec),1)
            self.assertFalse(lab.improved(x,rec[0],rec))

    def test_exhaustion(self):
        self.assertTrue(lab.FROZEN)
        m = lab.manifest([])
        self.assertTrue(m["frozen"])
        self.assertEqual(m["available"],[])
        self.assertEqual({k:len(v) for k,v in m["frontier"].items()},dict(T08=2,T10=3,T12=4,T15=6))
        self.assertEqual(mirror.submit(self.x,None,0,None)["status"],"frozen")
        with patch.object(lab,"FROZEN",False):
            ceiling=[dict(case="T08",role="challenger",count=25,value=100000)]
            self.assertFalse(lab.available("T08",ceiling))
            args=Namespace(role="challenger",issue=None,seed=5,case="T08")
            self.assertIsNone(mirror.choose(args,ceiling,{}))

    def test_rejections(self):
        for x in [dict(self.x,start=303),dict(self.x,role=[]),dict(self.x,case={}),
                  dict(self.x,right=-238),dict(self.x,start=318),dict(self.x,uid=9)]:
            with self.assertRaises(ValueError):
                lab.validate(x)
        self.assertEqual(replay([issue(24,lab.payload(dict(self.x,start=280)))])[1][24],"invalid")

    def test_submit(self):
        with patch.object(lab,"FROZEN",False), \
                patch.object(mirror.quest,"inbox",return_value=[]), \
                patch.object(mirror.quest,"github",side_effect=[self.original["user"],self.original]) as api, patch("builtins.print"):
            self.assertEqual(mirror.submit(self.x,None,0,None)["status"],"pending")
            self.assertEqual(api.call_count,2)
            self.assertEqual(api.call_args.kwargs["data"],lab.payload(self.x))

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
        self.assertIsNone(mirror.choose(args,rows,{},lab))
        with patch.object(lab,"FROZEN",False):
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

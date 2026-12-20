"""MA-007. Exercise both roles without posting to GitHub."""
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
import ris


def issue(n,msg,uid=8):
    return dict(msg,number=n,state="open",user=dict(type="User",id=uid,login=f"user{uid}"))


def run(rows):
    index = Registry(rows)
    records,rec = ris.ledger(index.submissions)
    book = index.finish(rec)
    return records,{int(k):v["status"] for k,v in rec.items()},book["results"]


def tagged(msg,n=501):
    return dict(msg,title=f"SNR Agent #{n} | "+msg["title"])


class TestRIS(unittest.TestCase):
    def setUp(self):
        self.x = dict(ris.DEMO,case="T12",start=302,end=320,left=-360,right=-241)
        self.original = issue(502,ris.payload(self.x))
        self.parent = run([self.original])[0][0]
        self.y = ris.defense(self.parent)
        self.reply = issue(503,ris.payload(self.y),9)

    def test_reference(self):
        self.assertEqual(ris.GRID,list(range(280,329,2)))
        for name,n in [("sim",282),("meas",140)]:
            d = ris.DATA[name]
            self.assertEqual(len(d["angle_udeg"]),n)
            self.assertEqual([len(row) for row in d["mdB"]],[n]*25)
            self.assertGreater(ris.contrast(name,-350,-250)[14],10000)
        r = ris.challenge(ris.DEMO)
        self.assertEqual(r["sim"],[11044,11921,13184,14913,16612])
        self.assertEqual(r["meas"],[4644,6104,5944,8665,9823])
        self.assertEqual(r["value"],177)
        self.assertEqual(ris.stress(ris.DEMO),dict(shift=0,corrected=[5644,7104,6944,9665,10823],
                         rescued=1,count=5,value=5644,state="narrowed"))
        for x in [ris.DEMO,dict(ris.DEMO,end=304,left=-355)]:
            self.assertEqual(run([issue(1,ris.payload(x))])[1][1],"not_improved")

    def test_identity(self):
        rows = [issue(501,payload("agent",dict(name="rx",model="abc"))),
                issue(502,tagged(ris.payload(self.x))),
                issue(503,ris.payload(self.y)),issue(504,tagged(ris.payload(self.y)),9),
                issue(505,ris.payload(self.y),9),issue(506,ris.payload(self.y),10),
                issue(507,ris.payload(self.x),10),
                issue(508,payload("verify",dict(issue=505,digest="9f2633928abd86ccc6dc",value=5592)),10)]
        records,status,results = run(rows[::-1])
        self.assertEqual(status,{501:"registered",502:"verified",503:"self_review",504:"invalid",
                                 505:"verified",506:"duplicate",507:"not_improved",508:"reproduced"})
        self.assertEqual(records[0]["agent"],501)
        self.assertEqual(records[0]["value"],893)
        self.assertEqual(records[1]["state"],"narrowed")
        self.assertEqual(records[1]["rescued"],2)
        self.assertEqual(records[1]["shift"],-1)
        self.assertEqual(ris.manifest(records)["points"],0)
        self.assertEqual(ris.pending(records),[])
        for r in results:
            self.assertEqual(account.reproduce(r,results)["value"],r["value"])

    def test_stale(self):
        for parent in [dict(self.original,state="closed"),dict(self.original,number=506),
                       issue(502,ris.payload(dict(self.x,left=-355))),dict(self.original,pull_request={})]:
            self.assertEqual(run([parent,self.reply])[1][503],"stale")
        for y in [dict(self.y,case="T10"),dict(self.y,digest="f"*20),dict(self.y,issue=999)]:
            self.assertEqual(run([self.original,issue(504,ris.payload(y),9)])[1][504],"stale")

    def test_bad_data(self):
        for x in [dict(self.x,start=303),dict(self.x,role=[]),dict(self.x,case={}),
                  dict(self.x,right=-238),dict(self.x,start=318),dict(self.x,uid=9),
                  dict(self.y,issue=True),dict(self.y,corrected=[True]*10),dict(self.y,shift=1.0)]:
            with self.assertRaises(ValueError):
                ris.validate(x)
        for x in [dict(self.y,shift=0),dict(self.y,corrected=[1]*10),dict(self.x,start=280)]:
            self.assertEqual(run([self.original,issue(504,ris.payload(x),9)])[1][504],"invalid")
        for body in [None,"[]","{}"," "*1025,'{"shift":1,'+self.reply["body"][1:]]:
            self.assertEqual(run([self.original,dict(self.reply,body=body)])[1][503],"invalid")

    def test_client(self):
        for k in ris.LIMITS:
            x = mirror.search(k,96,5)
            self.assertGreater(ris.challenge(x)["value"],0)
            rec = run([issue(1,ris.payload(x))])[0]
            self.assertEqual(len(rec),1)
            self.assertFalse(ris.improved(x,rec[0],rec))
        args = Namespace(role="auto",issue=None,seed=8,case=None)
        self.assertEqual(mirror.choose(args,[self.parent],9,{})[0],"defender")
        self.assertEqual(mirror.choose(args,[self.parent],8,{})[0],"challenger")
        args.role="defender"
        self.assertIsNone(mirror.choose(args,[self.parent],9,{(ris.TASK,"D12"):1}))
        with patch.object(mirror.quest,"inbox",return_value=[self.original]), \
                patch.object(mirror.quest,"github",return_value=self.original["user"]) as api:
            self.assertEqual(mirror.submit(self.y,None,0,None)["status"],"self_review")
            api.assert_called_once_with("user")
        with patch.object(mirror.quest,"inbox",return_value=[self.original]), \
                patch.object(mirror.quest,"github",side_effect=[self.reply["user"],self.reply]) as api, patch("builtins.print"):
            self.assertEqual(mirror.submit(self.y,None,0,None)["status"],"pending")
            self.assertEqual(api.call_count,2)
            self.assertEqual(api.call_args.kwargs["data"],ris.payload(self.y))

    def test_exhaustion(self):
        ceiling=[dict(case="T08",role="challenger",count=25,value=100000)]
        self.assertFalse(ris.available("T08",ceiling))
        args=Namespace(role="challenger",issue=None,seed=5,case="T08")
        self.assertIsNone(mirror.choose(args,ceiling,8,{}))

    def test_claims(self):
        for role in ("challenger","defender"):
            for k in ris.LIMITS:
                c=mirror.Claim(role,k,21)
                item=dict(c.payload("running"),id=10,user=dict(login="test"),
                          issue_url="https://api.github.com/"+activity.THREAD,updated_at="2026-01-01T12:00:00Z")
                self.assertEqual(activity.decode(item)["seed"],c.key()[1])
                item["body"]=item["body"].replace("mirror","focus")
                self.assertIsNone(activity.decode(item))


if __name__=="__main__":
    unittest.main()

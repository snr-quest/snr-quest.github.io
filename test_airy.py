"""No publication. Exercise the C-MA-008-Occluded-Robust-Focusing board, client and frozen intervals."""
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
        self.assertEqual([r["count"] for r in lab.CONTROLS.values()],[79,69,53,23,70,60,24,0])
        self.assertEqual(lab.challenge(lab.DEMO),dict(first=38,last=90,count=53,value=801969))
        s=lab.stress(lab.DEMO)
        self.assertEqual((s["count"],s["shift"],s["value"]),(24,40,765072))
        self.assertEqual(replay([issue(1,lab.payload(lab.DEMO))])[1][1],"not_improved")

    def test_search(self):
        for k in lab.LIMITS:
            x=lab.search(k,256 if k in lab.PREFERRED else 128,5)
            r=lab.challenge(x)
            self.assertTrue(lab.improved(x,r,[]))
            self.assertEqual(r["last"]-r["first"]+1,r["count"])
            self.assertEqual(r["value"],min(lab.coverage(x["amps"],k)[r["first"]:r["last"]+1]))
        self.assertEqual(lab.longest([1,1,0,2,3,0,2,2],1),dict(count=2,first=3,last=4,value=2))
        self.assertEqual(lab.longest([3,2,1,1],4)["count"],0)

    def test_common_coverage(self):
        self.assertEqual([b["count"] for b in lab.BENCHMARKS.values()],[80,69,57,0])
        self.assertEqual([b["issue"] for b in lab.BENCHMARKS.values()],[33,34,35,None])
        for k in lab.PREFERRED:
            for x in lab.ARCHIVE.values():
                y=dict(x,case=k)
                self.assertFalse(lab.ledger([issue(1,lab.payload(y))])[0])
        self.assertEqual([lab.comparison(x)["common"]["count"] for x in lab.ARCHIVE.values()],[0,0,53,0])
        # Each offset passes five points, but the intervals do not intersect.
        with patch.object(lab,"profile",side_effect=lambda a,k:[800000]*5+[0]*5 if k<0 else [0]*5+[800000]*5):
            self.assertEqual(lab.measure([1]*8,"R80")["count"],0)
        x=lab.search("R80",128,5)
        self.assertIsNotNone(x)
        rows,states,results=replay([issue(91,lab.payload(x)),issue(92,lab.payload(x),3)])
        self.assertEqual(states,{91:"verified",92:"not_improved"})
        self.assertEqual(account.reproduce(results[0],results)["value"],rows[0]["value"])
        report=lab.manifest(rows)["comparisons"]["91"]
        self.assertEqual(min(report["per_offset_min"]),rows[0]["value"])
        self.assertEqual(report["extra_samples"],rows[0]["count"]-24)
        self.assertEqual(report["uniform_min_on_common"],min(lab.coverage([1]*8,"R80")[rows[0]["first"]:rows[0]["last"]+1]))
        self.assertIn(mirror.choose(Namespace(seed=7,case=None),[],{},lab),lab.PREFERRED)

    def test_rejections(self):
        for candidate in (dict(self.x,amps=[2]*8),dict(self.x,amps=[1]*7+[True]),dict(self.x,extra=5),
                          dict(self.x,amps=[1]*7+[17]),dict(self.x,role="defender")):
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

"""Integration checks use only hash-matched ETH files. Run senf.py --fetch first."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import activity
from identity import Registry, payload
import senf
import senf_data
import sidelobes as lab


def issue(n,msg,uid=8):
    return dict(msg,number=n,state="open",user=dict(type="User",id=uid,login=f"user{uid}"))


class TestSenf(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.obj = lab.search("F45",64,13)
        cls.result = lab.evaluate(cls.obj)

    def test_source(self):
        self.assertEqual(set(senf_data.FILES),set(senf_data.HASHES))
        self.assertEqual(len(senf_data.fields()),32)
        self.assertEqual(lab.replay()["example_mdB"],9175)
        with self.assertRaises(ValueError):
            senf_data.checked(senf_data.FILES[0],b"stale cache")
        self.assertEqual([lab.threshold(k) for k in lab.TARGETS],[999,1211,2415,9175])
        obj=lab.references()["example"]["candidate"]
        self.assertEqual(lab.ledger([issue(3,lab.payload(obj))])[1]["3"]["status"],"not_improved")

    def test_grid(self):
        self.assertGreater(self.result["value"],3995)
        self.assertEqual(len(self.result["window_db"]),3)
        self.assertEqual(self.obj,lab.search("F45",64,13))
        # A single deep null and a mere shoulder are not qualifying side peaks.
        h=[-50.0]*421
        h[210]=0
        h[59:62]=[-22,-20,-22]
        s=h.copy()
        s[60]=-50
        self.assertEqual(lab.compare(210,s,h)["value"],0)
        s[59:62]=[-27,-40,-28]
        self.assertEqual(lab.compare(210,s,h)["value"],5000)
        h[61:210]=[-22]*149
        self.assertEqual(lab.compare(210,s,h)["value"],0)
        h[61:210]=[-22]+[-50]*148
        s[209]=-1
        self.assertFalse(lab.compare(210,s,h)["main_ok"])
        self.assertEqual(lab.compare(210,s,h)["value"],0)
        edge=[-50.0]*421
        edge[210]=0
        edge[2:5]=[-22,-20,-22]
        edge_s=edge.copy()
        edge_s[2:5]=[-27,-40,-28]
        res=lab.compare(210,edge_s,edge)
        self.assertEqual(res["peak"],3)
        self.assertEqual(res["sector_db"],{"3":7,"5":None})

    def test_schema(self):
        for amps in ([],[1]*31,[1]*33,[2]*32,[True]+[1]*31,[1.0]*32,[0]+[1]*31,[9]+[1]*31):
            with self.assertRaises(ValueError):
                lab.validate(dict(self.obj,amps=amps))
        for bad in (None,[],dict(self.obj,case=[]),dict(self.obj,task="else"),dict(self.obj,value=100)):
            with self.assertRaises(ValueError):
                lab.validate(bad)
        msg=lab.payload(self.obj)
        for bad in (dict(msg,title=msg["title"]+"0"),dict(msg,body="x"*513),
                    dict(msg,body='{"case":"F45",'+msg["body"][1:]),dict(msg,body="{}")):
            self.assertEqual(lab.ledger([issue(7,bad)])[1]["7"]["status"],"invalid")

    @patch("sidelobes.threshold",return_value=3995)
    def test_registry_and_reproduction(self,_mock_floor):
        msg=lab.payload(self.obj)
        tagged=dict(msg,title="SNR Agent #5 | "+msg["title"])
        result=dict(issue=7,value=self.result["value"],digest=msg["title"].split()[-1])
        check=payload("verify",result)
        rows=[issue(5,payload("agent",dict(name="probe",model="local"))),
              issue(6,tagged,9),issue(7,tagged),issue(8,msg),issue(9,check),issue(10,check,9),
              issue(11,lab.payload(lab.candidate("F45",[1]*32)))]
        reg=Registry(reversed(rows))
        records,receipts=lab.ledger(reg.submissions)
        book=reg.finish(receipts)
        self.assertEqual([receipts[str(i)]["status"] for i in range(6,12)],
                         ["invalid","verified","not_improved","self_review","reproduced","not_improved"])
        self.assertEqual(records[0]["agent"],5)
        self.assertEqual(lab.manifest(records)["cases"][-1]["current"]["value"],result["value"])
        self.assertEqual(account.reproduce(book["results"][0]),result)
        with patch("quest.inbox",return_value=reg.submissions),patch("quest.github") as api:
            self.assertEqual(senf.submit(self.obj,None,0,None)["status"],"not_improved")
            api.assert_not_called()

    def test_claim(self):
        for i,key in enumerate(lab.TARGETS,1):
            scan=senf.Scan(key,10)
            raw=dict(scan.payload("running"),issue_url="https://api.github.com/"+activity.THREAD,
                     id=i,user=dict(login="agent"),updated_at="2026-12-20T00:00:00Z")
            self.assertEqual(activity.decode(raw)["seed"],key)
            for bad in ("study 1","focus 0","focus 5","seed 1"):
                self.assertIsNone(activity.decode(dict(raw,body=raw["body"].replace(f"focus {i}",bad))))
        self.assertEqual(senf.choose(1,{(lab.TASK,k) for k in ("F00","F15","F30")},[]),"F45")


if __name__=="__main__":
    unittest.main()

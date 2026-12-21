"""No publication. Exercise the SP-002 concentration, replay, identity and paired submissions."""
from argparse import Namespace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import activity
import window_energy as lab
import window_replay
from identity import Registry,payload
import mirror


def issue(n,msg,uid=2):
    return dict(msg,number=n,state="open",user=dict(id=uid,type="User",login=f"tester{uid}"))


def replay(items):
    index=Registry(items)
    rows,rec=lab.ledger(index.submissions)
    book=index.finish(rec)
    return rows,{int(k):v["status"] for k,v in rec.items()},book["results"]


class EnergyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.x=lab.search("E99Q",128,1)
        cls.original=issue(22,lab.payload(cls.x))
        cls.parent=replay([cls.original])[0][0]
        cls.y=lab.defense(cls.parent)
        cls.reply=issue(23,lab.payload(cls.y),3)

    def test_controls(self):
        book=lab.manifest([])
        self.assertEqual((book["window"],book["bits"],book["samples"]),([-30,30],9,61))
        self.assertEqual([r["energy"] for r in book["cases"]],
                         [946004,977799,992995,932023,971967,991804])
        self.assertEqual(list(lab.FLOORS.values()),[553982,482909,330887,89247,49839,15338])
        for r in book["cases"]:
            x=r["candidate"]
            self.check_replay(x)
            self.assertEqual(replay([issue(1,lab.payload(x))])[1][1],"not_improved")
        with patch.object(window_replay,"replay",return_value=[0,0,0]):
            with self.assertRaises(ValueError):
                lab.stress(lab.DEMO)

    def check_replay(self,x):
        score=lab.challenge(x)
        r=lab.stress(x)
        self.assertGreaterEqual(score["energy"],10000*lab.LIMITS[x["case"]])
        self.assertGreaterEqual(r["value"],score["energy"])
        self.assertLessEqual(r["checks"][2],score["rhs"])
        if x["shape"][2]:
            diff,share=window_replay.raw_witness(tuple(x["shape"]))
            self.assertLess(diff,1e-10)
            self.assertGreaterEqual(share,score["energy"]/1e6)
            self.assertEqual(score["half"]-score["rhs"],score["value"])
        else:
            self.assertLessEqual(score["step_ratio"],1000000)

    def test_envelope(self):
        from math import sin,pi,fsum
        previous=0
        for width in range(240,471):
            v=lab.concentration(width)/1e6
            step=20*pi*width/1e4/256
            area=step/3*(1+fsum((1 if k==256 else 4 if k%2 else 2)*
                              (sin(k*step)/(k*step))**4 for k in range(1,257)))
            self.assertLessEqual(v,6*area/pi-1)
            self.assertGreaterEqual(v,previous)
            previous=v

    def test_search(self):
        for k in lab.LIMITS:
            x=lab.search(k,128,1)
            self.check_replay(x)
            self.assertTrue(lab.improved(x,lab.challenge(x),[]))
            self.assertIsNone(lab.search(k,128,1,[dict(role="challenger",case=k,candidate=x,value=1000000)]))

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
        self.assertEqual(rows[1]["value"],lab.stress(self.x)["value"])
        for record in results:
            self.assertEqual(account.reproduce(record,results)["value"],record["value"])

    def test_rejections(self):
        for shape in ([],[21100,390,True],[21100,390,1],[21100,390.0,0],[18000,239,0],
                      [29001,390,0],[21100,240,0],[29000,470,0],[21100,390,0,0]):
            with self.assertRaises(ValueError):
                lab.challenge(dict(lab.DEMO,shape=shape))
        for shape in ([21100,390,0],[21100,390,90001],[21100,390,90000],[21100,390,1]):
            with self.assertRaises(ValueError):
                lab.challenge(dict(lab.control("E99R"),shape=shape))
        for candidate in (dict(self.x,task="error-sensing-v2"),dict(self.x,extra=5),dict(self.x,case="B05"),
                          dict(self.y,issue=True),dict(self.y,checks=[1]*4),dict(self.y,checks=[True]*3)):
            with self.assertRaises(ValueError):
                lab.validate(candidate)
        for msg,expected in [(dict(self.y,checks=[1]*3),"invalid"),
                             (dict(self.y,digest="0"*20),"stale"),(dict(self.y,case="E90R"),"stale")]:
            self.assertEqual(replay([self.original,issue(23,lab.payload(msg),3)])[1][23],expected)
        repeated=self.original["body"].replace("{",'{"case":"E99Q",')
        self.assertEqual(replay([dict(self.original,body=repeated)])[1][22],"invalid")
        changed=issue(22,lab.payload(lab.search("E99Q",128,2)))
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
                c=mirror.Claim(role,k,3,lab)
                item=dict(c.payload("running"),id=10,user=dict(login="test"),
                          issue_url="https://api.github.com/"+activity.THREAD,updated_at="2026-01-01T12:00:00Z")
                self.assertEqual(activity.decode(item)["seed"],c.key()[1])


if __name__=="__main__":
    unittest.main()

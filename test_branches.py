"""Independent replay of the del16 partition and of both certificate types. No network."""
from pathlib import Path
from types import SimpleNamespace
from itertools import combinations
import json
import sys
import unittest
from unittest.mock import patch
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
import branches as b
import branch
import activity
import board
import quest
from desk import summarize


def entry(obj,n,user="Tester"):
    return dict(b.payload(obj),number=n,state="open",user=dict(login=user,id=51,type="User"))


def options(**kwargs):
    return SimpleNamespace(**dict(dict(branch="1",kind="pack",seed=42,offline=True,track=False,
                                   submit=False,trials=32,wait=0,answer=None),**kwargs))


class BranchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r=b.region()
        cls.pack=cls.r.search(1,"pack",42,32)
        cls.cover=cls.r.search(20,"cover",42,32)
        cls.rows=b.ledger()[0]["cases"]

    def test_all_branches(self):
        def descendants(x):
            s=f"{x:016b}"
            return {s[:i]+s[i+1:j]+s[j+1:] for i,j in combinations(range(16),2)}
        outer=[self.r.pool[i] for i in self.r.outer]
        d={x:descendants(x) for x in self.r.pool}
        fixed=set().union(*(descendants(x) for x in self.r.frozen))
        self.assertTrue(all(not fixed&v for v in d.values()))
        # Reconstruct the entire pool independently via strings.
        for x in range(65536):
            if x not in d:
                s=f"{x:016b}"
                self.assertTrue(any(s[:i]+s[i+1:j]+s[j+1:] in fixed for i,j in combinations(range(16),2)))
        all_ok={xs for n in range(17) for xs in combinations(outer,n)
                if all(not d[x]&d[y] for x,y in combinations(xs,2))}
        self.assertEqual(len(all_ok),1140)
        self.assertEqual(all_ok,{tuple(r["take"]) for r in self.rows})
        self.assertEqual((self.rows[0]["size"],self.rows[-1]["size"]),(2403,3730))
        for row in self.rows:
            self.assertLessEqual(row["low"],row["high"])
            self.assertEqual(row["need"]+len(row["take"]),100)
        for n in (1,20,500,1140):
            spec=self.r.spec(n)
            self.assertEqual(spec["remaining"],[x for x in self.r.pool if x not in outer
                and all(d[x].isdisjoint(d[y]) for y in self.rows[n-1]["take"])])
            for kind,data in zip(("pack","cover"),self.r.baseline(n)):
                self.assertEqual(self.r.check(dict(task=b.VERSION,branch=n,kind=kind,data=data)),len(data))

    def test_bad_certificates(self):
        self.assertGreater(self.r.check(self.pack),self.rows[0]["low"])
        self.assertLess(self.r.check(self.cover),self.rows[19]["high"])
        p=self.pack["data"]
        c=self.cover["data"]
        for bad in [dict(self.pack,branch=True),dict(self.pack,branch=0),dict(self.pack,data=[True]),
                    dict(self.pack,data=[p[0],p[0]]),dict(self.pack,data=[self.r.frozen[0]]),
                    dict(self.pack,task="fake"),dict(self.pack,score=227),dict(self.cover,data=c[1:]),
                    dict(self.cover,data=[c[0],*c]),dict(self.cover,data=[[],*c]),
                    dict(self.pack,kind="cover",data=[p[:2]]),dict(self.cover,kind="pack",data=max(c,key=len))]:
            with self.assertRaises(ValueError):
                self.r.check(bad)

    def test_rank_withdrawal_and_receipts(self):
        a=entry(self.pack,27)
        other=entry(self.pack,28,"B")
        proof=entry(self.cover,29)
        invalid=dict(proof,number=30,body="{}")
        rep,rec,win=b.ledger([other,invalid,proof,a,dict(proof,pull_request={},number=40)])
        self.assertEqual([rec[str(n)]["status"] for n in range(27,31)],
                         ["verified","no_improvement","verified","invalid"])
        self.assertNotIn("40",rec)
        self.assertEqual(win[1,"pack"],self.pack)
        self.assertEqual(len(rep["cases"][0]["history"]),1)
        self.assertEqual(board.with_issues([],[a,proof]),([],{}))
        boards={k:dict(repo=activity.REPO,baseline=v,entries=[])
                for k,v in {**board.REFERENCES,board.PILOT:board.BASE}.items()}
        summary=summarize(boards,region=rep)
        self.assertEqual(summary["ranking"][0]["points"],2)
        self.assertEqual(summary["branch_results"],2)
        rep,_,_=b.ledger([dict(a,state="closed"),other])
        self.assertEqual(rep["cases"][0]["history"][0]["user"],"b")
        self.assertEqual(rep["cases"][19],self.rows[19])

    def test_offline_cli_no_writes(self):
        with tempfile.TemporaryDirectory() as tmp,patch.object(branch,"ROOT",Path(tmp)),\
             patch.object(quest,"github",side_effect=AssertionError),patch.object(quest,"public",side_effect=AssertionError):
            result=branch.run(options())
            self.assertFalse(result["posted"])
            path=Path(result["certificate"])
            self.assertEqual(json.loads(path.read_bytes()),self.pack)
            self.assertEqual(branch.run(options(answer=path))["status"],"eligible")
            with self.assertRaises(ValueError):
                branch.run(options(track=True))

    def test_post_once_and_claim(self):
        posts=[]
        activities=[]
        def api(endpoint,data=None,paginate=False,method="POST"):
            if endpoint==activity.ISSUES:
                posts.append(dict(data,state="open",user=dict(login="Tester",id=51,type="User"),number=31))
                return posts[-1]
            if paginate:
                return [posts if endpoint.startswith(activity.ISSUES+"?") else []]
            self.assertEqual(endpoint,activity.THREAD+"/comments" if not activities else activity.ISSUES+"/comments/8")
            item=dict(data,id=8,user=dict(login="tester"),issue_url="https://api.github.com/"+activity.THREAD,
                      updated_at="2026-12-18T00:00:00Z")
            activities.append(activity.decode(item))
            return item
        with tempfile.TemporaryDirectory() as tmp,patch.object(branch,"ROOT",Path(tmp)),patch("builtins.print"),\
             patch.object(quest,"github",api),patch.object(quest,"public",side_effect=lambda path:b.ledger(posts)[1]):
            result=branch.run(options(offline=False,track=True,submit=True,wait=1))
            self.assertEqual(result["status"],"verified")
            self.assertEqual([r["state"] for r in activities],["running","checking","finished"])
            self.assertEqual(activities[0]["seed"],"B0001")
            self.assertEqual(branch.post(self.pack,1,None)["status"],"no_improvement")
            self.assertEqual(len(posts),1)

    def test_limits(self):
        claimed={(b.TASK,"B0001"):{}}
        self.assertEqual(branch.select(self.rows,"pack","auto",claimed,0) in range(2,26),True)
        self.assertEqual(b.status(dict(low=90,high=92,need=93)),"excluded")
        self.assertEqual(b.status(dict(low=93,high=98,need=93)),"reached")
        self.assertEqual(b.status(dict(low=92,high=93,need=93)),"open")


if __name__=="__main__":
    unittest.main()

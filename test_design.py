"""Optimizer, physical derivatives, admission and legacy separation."""
from datetime import datetime,timezone
from fractions import Fraction
from itertools import combinations
import math
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
sys.path.insert(0,str(Path(__file__).resolve().parent))
from test_identity import issue
import account, activity, design, identity, quest
from assumption_probe import full_bound
import design_loss as d


class Design(unittest.TestCase):
    def test_against_exhaustive(self):
        for model in ("sphere","quad","flat","spread","fresnel"):
            free=model not in ("sphere","quad")
            for r,s in [(2400,-7500),(3567,4210),(16000,7500),(6600,0)]:
                rows=d.coefficients(model,r,s)[:14]
                layouts=((0,*subset,13) for subset in combinations(range(1,13),5))
                winner=max(layouts,key=lambda a:Fraction(*d.information(rows,a,free)))
                self.assertEqual(d.optimize(rows,free,7)[0],winner)
        # All interior choices tie. Pruning must retain the lexicographic winner.
        rows=[(1,0,0,1,0)]+[(1,0,0,0,1)]*8
        self.assertEqual(d.optimize(rows,False,4)[0],(0,1,2,8))

    def test_full_fisher(self):
        for model in ("sphere","quad","flat","spread","fresnel"):
            free=model not in ("sphere","quad")
            spec=(model not in ("quad","fresnel"),free,False,model in ("fresnel","spread"))
            for r,s in [(2400,7500),(3301,-6975),(6400,0),(16000,5000)]:
                rows=d.coefficients(model,r,s)
                for a in (d.UNIFORM,d.design(model,r,s)):
                    n,den=d.information(rows,a,free)
                    bound=d.S**3*den/(2*n*(1-(s/10000)**2))
                    other=full_bound(a,r/100,spec,math.asin(s/10000))
                    self.assertAlmostEqual(bound/other,1,delta=5e-6)

    def test_inputs_and_controls(self):
        for task in d.TASKS:
            for key in d.cases(task):
                x=d.control(key)
                for r,s in [(x["range100"],5000),(d.BANDS[int(key[1:])][0],-7500)]:
                    result=d.evaluate(d.candidate(key,r,s))
                    self.assertTrue(0<=result["value"]<=result["penalty"])
                    for layout in ("simple","optimal"):
                        sites=result[layout]
                        self.assertEqual((len(set(sites)),min(sites),max(sites)),(12,0,32))
                for bad in [dict(x,a=[]),dict(x,range100=True),dict(x,range100=100),
                            dict(x,sin10000=-7501),dict(x,case="P32"),dict(x,task="crb-array-v1")]:
                    with self.assertRaises(ValueError):
                        d.evaluate(bad)
        self.assertEqual(d.evaluate(d.control("A128"))["value"],0)
        self.assertNotIn("peer_value",d.evaluate(d.control("C32")))
        a32=d.evaluate(d.candidate("A32",3200,5000))
        w32=d.evaluate(d.candidate("W32",3200,5000))
        self.assertEqual(a32["peer_value"],w32["value"])
        self.assertEqual(a32["diff"],-w32["diff"])
        grid=d.paired_grid()
        self.assertEqual(len(grid),8)
        for row in grid:
            self.assertEqual(row["diff"],row["a_loss"]-row["w_loss"])
            self.assertEqual(row["a_loss"],d.evaluate(d.candidate(f"A{row['band']}",row["range100"],row["sin10000"]))["value"])

    def test_issue_and_reservation(self):
        x=d.candidate("C32",2400,7500)
        msg=d.payload(x)
        items=[issue(2,42,msg),issue(3,43,msg),issue(4,44,dict(msg,body="{}")),
               issue(5,45,d.payload(d.control("C32")))]
        reg=identity.Registry(items)
        records,receipts=d.ledger(reg.submissions)
        self.assertEqual([receipts[str(i)]["status"] for i in range(2,6)],
                         ["verified","duplicate","invalid","not_improved"])
        self.assertEqual(account.reproduce(reg.finish(receipts)["results"][0])["value"],120175)
        self.assertEqual(len(records),1)
        with patch.object(quest,"inbox",return_value=reg.submissions),patch.object(quest,"github") as api:
            self.assertEqual(design.submit(x,None,0,None)["status"],"not_improved")
            api.assert_not_called()
        for task in d.TASKS:
            for key in d.cases(task):
                c=design.Claim(task,key,12)
                raw=dict(c.payload("running"),id=101,user={"login":"example"},
                         issue_url="https://api.github.com/"+activity.THREAD,
                         updated_at=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
                self.assertEqual(activity.decode(raw)["seed"],key)


if __name__=="__main__":
    unittest.main()

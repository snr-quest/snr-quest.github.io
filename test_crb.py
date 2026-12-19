"""Independent gradient checks, certificate bounds and public replay with synthetic identities."""
from datetime import datetime, timezone
from decimal import Decimal, localcontext
import math
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import activity
import crb
import crb_tasks
import formal
import identity
import mw_check
import quest
import s01_wavefront as s01
from test_identity import action,issue


class NearField(unittest.TestCase):
    def test_reference_derivatives_and_flip(self):
        for r in (5,10,20):
            for angle in (0,30):
                for sphere in (True,False):
                    c=s01.crb(angle,r,sphere)
                    self.assertTrue(math.isclose(c,s01.crb(angle,r,sphere,s01.numerical),rel_tol=1e-6))
                self.assertAlmostEqual(s01.crb(angle,r,False),s01.second_order_check(angle))
        self.assertLess(s01.crb(0,10,False),s01.crb(30,10,False))
        self.assertGreater(s01.crb(0,10,True),s01.crb(30,10,True))
        self.assertLess(s01.crb(0,20,True),s01.crb(30,20,True))

    def test_intervals(self):
        with localcontext() as ctx:
            ctx.prec=65
            for d in crb.RANGES:
                for i in range(33):
                    r,m=Decimal(2*d),Decimal(i)
                    path=(r*r+m*m-r*m).sqrt()
                    a,b,c,e=crb.bounds(d,i)
                    # Direct, un-rationalized derivative.
                    exact=(1-(r-m/2)/path)*8*r*r/3
                    self.assertTrue(a<=crb.SCALE*r*m/path<=b)
                    self.assertTrue(c<=crb.SCALE*exact<=e)

    def test_margins_and_full_fisher_inversion(self):
        for d,target in zip(crb.RANGES,(127036,84381,45313)):
            obj=crb.REFERENCES[d]
            self.assertEqual(crb.score(obj),target)
            self.assertLess(crb.score(dict(obj,a=obj["b"],b=obj["a"])),0)
            for layout in (obj["a"],obj["b"]):
                j,low,high=crb.info(d,layout)
                self.assertLess(high-low,1e-10)
                for sphere,angular in [(False,j),(True,low)]:
                    cols=[s01.analytic(m/2,math.pi/6,d,sphere) for m in layout]
                    a=sum(x*x for x,y in cols)
                    b=sum(y*y for x,y in cols)
                    c=sum(x*y for x,y in cols)
                    expected=b/(2*(a*b-c*c))
                    self.assertTrue(math.isclose(expected,1/(1.5*math.pi**2*angular),rel_tol=1e-11))

    def test_bad_inputs(self):
        x=crb.REFERENCES[64]
        for bad in [[],dict(x,distance=64.0),dict(x,task="crb-v1"),dict(x,a=[False]+x["a"][1:]),
                    dict(x,b=[0]*12),dict(x,b=x["b"][:-1]),dict(x,a=x["a"][::-1]),
                    dict(x,owner_id=3),dict(x,a=[1]+x["a"][1:]),dict(x,a=x["b"])]:
            with self.assertRaises(ValueError):
                crb.payload(bad)
        first=issue(4,23,crb.payload(x))
        reg=identity.Registry([dict(first,body=first["body"].replace("{",'{"distance":32,')),
                               dict(first,number=5,title=first["title"]+"1")])
        rows,recs=crb.ledger(reg.submissions)
        self.assertFalse(rows)
        self.assertTrue(all(r["status"]=="invalid" for r in recs.values()))

    def test_record_attribution_and_replay(self):
        # Lower only the fixture threshold. Production reference submissions cannot earn credit.
        ref=crb.REFERENCES[32]
        first=issue(8,24,crb.payload(ref))
        self.assertEqual(crb.ledger([first])[1]["8"]["status"],"not_improved")
        claim=action(7,24,"agent",name="Solver",model="A")
        tagged=dict(first,title="SNR Agent #7 | "+first["title"])
        reg=identity.Registry([claim,tagged,dict(first,number=9),dict(tagged,number=10,user=issue(1,22,{})["user"])])
        with patch.dict(crb.REFERENCES,{32:crb.search(32,96,17)}):
            rows,recs=crb.ledger(reg.submissions)
        book=reg.finish(recs)
        self.assertEqual([x["issue"] for x in rows],[8])
        self.assertEqual(rows[0]["agent"],7)
        self.assertEqual(recs["9"]["status"],"not_improved")
        self.assertEqual(recs["10"]["status"],"invalid")
        self.assertEqual(account.reproduce(book["results"][0])["value"],127036)
        with patch.object(quest,"inbox",return_value=[]),patch.object(quest,"github") as api:
            self.assertEqual(crb.submit(ref,None,0,None)["status"],"not_improved")
            api.assert_not_called()
            with patch.dict(crb.REFERENCES,{32:crb.search(32,96,17)}),patch("builtins.print"):
                api.return_value={"number":8}
                self.assertEqual(crb.submit(ref,None,0,None)["status"],"pending")
                api.assert_called_once_with(quest.ISSUES,data=crb.payload(ref))

    def test_lean_routes_and_claims(self):
        self.assertEqual(len(crb_tasks.TASKS),12)
        for key,row in crb_tasks.TASKS.items():
            self.assertIn("#print axioms Estimation."+key,crb_tasks.source(key,"skip"))
            self.assertTrue(all(i in crb_tasks.TASKS and i<key for i in row["related"]))
            msg=mw_check.payload(key,"grind")
            self.assertEqual(mw_check.parse(msg),(key,"grind"))
            with self.assertRaises(ValueError):
                mw_check.parse(dict(msg,body=msg["body"].replace("crb-v1","mw-v1")))
        item=issue(5,43,mw_check.payload("CR12","grind"))
        with patch.object(mw_check,"run_lean",return_value={"status":"verified","axioms":[]}) as run:
            winners,recs=mw_check.ledger(identity.Registry([item]).submissions,enabled=True)
            self.assertEqual(run.call_args.args[1],["Estimation.CR12"])
        self.assertEqual(winners["CR12"]["task"],"crb-v1")
        self.assertEqual(formal.choose({"CR01"},{("crb-v1","CR02"):1},"crb-v1"),"CR04")
        for claim in [formal.ProofClaim("CR12"),activity.Reservation(quest.github,crb.TASK,7,100)]:
            data=dict(claim.payload("running"),id=101,user={"login":"henry"},
                      issue_url="https://api.github.com/"+activity.THREAD,
                      updated_at=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
            parsed=activity.decode(data)
            self.assertEqual((parsed["task"],parsed["seed"]),claim.key())


if __name__=="__main__":
    unittest.main()

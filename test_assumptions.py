"""Offline integration tests for the near-field assumptions protocol."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import activity
import assume
import assumptions as aa
import identity
import quest
from test_identity import action,issue


class AssumptionTests(unittest.TestCase):
    def test_models_and_references(self):
        self.assertEqual(len(aa.IDS),16)
        self.assertEqual(set(aa.REFERENCES),set(aa.IDS))
        for group in aa.GROUPS.values():
            x,y = [aa.MODELS[name] for name in group["models"]]
            self.assertEqual(sum(a!=b for a,b in zip(x,y)),1)
        for key,obj in aa.REFERENCES.items():
            with self.subTest(case=key):
                table = aa.cross_check(obj,control=True)
                expected = []
                for row in table:
                    left,right = [row["variance_rad2"][k] for k in aa.GROUPS[key[0]]["models"]]
                    expected.extend([int((1-left[0]/left[1])*1e6),int((1-right[1]/right[0])*1e6)])
                    self.assertEqual(row["variance_rad2"]["free"],row["variance_rad2"]["control"])
                self.assertTrue(min(expected)>0)
                self.assertEqual(aa.evaluate(obj),dict(ppm=min(expected),gaps=expected))
                self.assertLess(aa.score(aa.candidate(key,obj["b"],obj["a"])),0)
                self.assertEqual(aa.score(aa.candidate(key,obj["a"],obj["a"])),0)
        self.assertEqual(aa.score(aa.REFERENCES["WALL"]),12547)

    def test_controls_and_single_points(self):
        pair = aa.candidate("GALL",*aa.DEMO)
        check = aa.cross_check(pair,control=True)
        results = check[0]["variance_rad2"]
        self.assertAlmostEqual(results["known"][0]*1e6,223.429139,places=5)
        self.assertAlmostEqual(results["decay"][1]*1e6,472.098209,places=5)
        self.assertAlmostEqual(results["absolute"][0]*1e6,35.636263,delta=0.001)
        self.assertLess(results["fresnel"][1],results["fresnel"][0])
        self.assertGreater(check[-1]["variance_rad2"]["fresnel"][1],check[-1]["variance_rad2"]["fresnel"][0])
        for group in aa.GROUPS:
            obj = aa.REFERENCES[group+"ALL"]
            singles = [aa.score(dict(obj,case=group+str(r))) for r in aa.RANGES]
            self.assertEqual(aa.score(obj),min(singles))
        with patch("assumption_probe.full_bound",return_value=1.0):
            with self.assertRaises(ValueError):
                aa.cross_check(pair)

    def test_bad_records(self):
        x = aa.REFERENCES["P32"]
        for bad in ([],dict(x,case=[]),dict(x,case="P99"),dict(x,case="P32\n"),
                    dict(x,task="crb-array-v1"),dict(x,points=1),dict(x,a=x["b"]),
                    dict(x,a=[False]+x["a"][1:]),dict(x,b=x["b"][::-1]),
                    dict(x,b=x["b"][:-1]),dict(x,a=[1]*12)):
            with self.assertRaises(ValueError):
                aa.payload(bad)
        first = issue(7,44,aa.payload(x))
        bad = [dict(first,body=first["body"].replace("{",'{"case":"P32",')),
               dict(first,number=8,title=first["title"]+"0"),dict(first,number=9,body="null"),
               dict(first,number=10,state="closed"),dict(first,number=11,body=" "*1025)]
        rows,receipts = aa.ledger(identity.Registry(bad).submissions)
        self.assertFalse(rows)
        self.assertEqual(set(receipts),{"7","8","9","11"})
        self.assertTrue(all(r["status"]=="invalid" for r in receipts.values()))

    def test_replay_attribution_and_receipt(self):
        x = aa.REFERENCES["G32"]
        first = issue(8,24,aa.payload(x))
        self.assertEqual(aa.ledger([first])[1]["8"]["status"],"not_improved")
        agent = action(7,24,"agent",name="Solver",model="A")
        tagged = dict(first,title="SNR Agent #7 | "+first["title"])
        forged = dict(tagged,number=10,user=issue(1,22,{})["user"])
        repeat = dict(first,number=9)
        digest = first["title"].split()[-1]
        check = dict(issue=8,digest=digest,value=aa.score(x))
        reg = identity.Registry([agent,tagged,repeat,forged,
                                 action(11,24,"verify",**check),action(12,45,"verify",**check)])
        # Lower only the simulated baseline. The real verifier rejects reference replays.
        with patch.dict(aa.FLOORS,{"G32":1}):
            records,receipts = aa.ledger(reg.submissions)
        book = reg.finish(receipts)
        self.assertEqual(len(records),1)
        self.assertEqual((records[0]["agent"],records[0]["owner_id"]),(7,24))
        self.assertEqual([receipts[str(i)]["status"] for i in range(8,13)],
                         ["verified","not_improved","invalid","self_review","reproduced"])
        self.assertEqual(account.reproduce(book["results"][0]),check)
        self.assertEqual(aa.manifest(records)["cases"][0]["best"]["issue"],8)

    def test_claims(self):
        for i,key in enumerate(aa.IDS,1):
            claim = assume.AuditClaim(key,5000)
            item = dict(claim.payload("running"),id=34,user={"login":"alice"},
                        issue_url="https://api.github.com/"+activity.THREAD,
                        updated_at=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
            parsed = activity.decode(item)
            self.assertEqual((parsed["task"],parsed["seed"]),claim.key())
            self.assertEqual(claim.seed,i)
            for bad in ("study 17","study 0","seed 1","lemma 1"):
                self.assertIsNone(activity.decode(dict(item,body=item["body"].replace("study "+str(i),bad))))
        blocked = {(aa.TASK,key):1 for key in aa.IDS[1:]}
        self.assertEqual(assume.choose(123,blocked,[]),aa.IDS[0])
        with self.assertRaises(ValueError):
            assume.choose(1,{(aa.TASK,key):1 for key in aa.IDS},[])

    def test_local_cli_and_post_guard(self):
        obj = aa.REFERENCES["WALL"]
        with patch.object(quest,"inbox",return_value=[]),patch.object(quest,"github") as api,patch("builtins.print"):
            for args in [["--case","G32","--trials","24","--seed","33"],["--replay"]]:
                with patch.object(sys,"argv",["assume.py",*args]):
                    assume.main()
            self.assertEqual(assume.submit(obj,None,0,None)["status"],"not_improved")
            api.assert_not_called()
            with patch.dict(aa.FLOORS,{"WALL":1}):
                api.return_value={"number":9}
                self.assertEqual(assume.submit(obj,None,0,None)["status"],"pending")
                api.assert_called_once_with(quest.ISSUES,data=aa.payload(obj))


if __name__=="__main__":
    unittest.main()

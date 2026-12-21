"""Finite-window Lean project, submission isolation and reference guardrails."""
from datetime import datetime, timezone
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT), str(ROOT/"formal")]
import activity
import check_sensing
import es_tasks as es
import formal
import identity
import mw_check
import sensing_certificate
from test_identity import issue


class ErrorSensingLab(unittest.TestCase):
    def test_reference(self):
        ref = sensing_certificate.reference()
        self.assertEqual((ref["case"], ref["samples"], ref["shape"]), ("B09", 61, [31,1,125,1]))
        source = (ROOT/"formal"/"SensingReference.lean").read_text(encoding="utf8")
        self.assertNotRegex(source, r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b")
        for part in ["def u : ℝ := 3 / 124", "def d : ℝ := u / 1000", "def h : ℝ := π / 24",
                     "def T : ℝ := 2 * π / 3", "Finset.Icc (-30 : ℤ) 30", "1024 * √(c*(2-c))"]:
            self.assertIn(part, source)
        reports = []
        for key in check_sensing.REQUIRED:
            self.assertIn("theorem "+key+" ", source)
            self.assertEqual(source.count("#print axioms ErrorSensing."+key+"\n"), 1)
            reports.append(f"'ErrorSensing.{key}' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
        log = "".join(reports)
        check_sensing.check(log)
        for invalid in [log.replace("propext", "sorryAx", 1), log+reports[0], log[:-len(reports[-1])]]:
            with self.assertRaises(ValueError):
                check_sensing.check(invalid)

    def test_routes(self):
        self.assertEqual(list(es.TASKS), [f"ES{i:02}" for i in range(1,17)])
        for key, row in es.TASKS.items():
            self.assertIn("#print axioms Sensing."+key, es.source(key, "skip"))
            self.assertTrue(all(k in es.TASKS and k < key for k in row["related"]))
            msg = mw_check.payload(key, "grind")
            self.assertEqual(mw_check.parse(msg), (key,"grind"))
            with self.assertRaises(ValueError):
                mw_check.parse(dict(msg, body=msg["body"].replace("es-v1","mw-v1")))
        for bad in ["sorry", "admit", "native_decide", "exact sorryAx", "import Mathlib", "axiom fake : False"]:
            with self.assertRaises(ValueError):
                mw_check.payload("ES01", bad)
        with self.assertRaises(ValueError):
            mw_check.payload("ES17", "rfl")

    def test_attribution(self):
        item = issue(5, 43, mw_check.payload("ES16","grind"))
        reg = identity.Registry([item, dict(item, number=6)])
        with patch.object(mw_check, "run_lean", return_value={"status":"verified","axioms":[]}) as run:
            winners, recs = mw_check.ledger(reg.submissions, enabled=True)
            run.assert_called_once()
            self.assertEqual(run.call_args.args[1], ["Sensing.ES16"])
        self.assertEqual(winners["ES16"]["task"], es.PROJECT)
        self.assertEqual(recs["6"]["status"], "duplicate")
        self.assertEqual(recs["6"]["first"], 5)

    def test_claims(self):
        self.assertEqual(formal.choose({"ES01"}, {(es.PROJECT,"ES02"):1}, es.PROJECT), "ES05")
        claim = formal.ProofClaim("ES16")
        data = dict(claim.payload("running"), id=101, user={"login":"henry"},
                    issue_url="https://api.github.com/"+activity.THREAD,
                    updated_at=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        parsed = activity.decode(data)
        self.assertEqual((parsed["task"],parsed["seed"]), claim.key())
        for bad in ["lemma 0", "lemma 17", "seed 16", "case 16"]:
            self.assertIsNone(activity.decode(dict(data, body=data["body"].replace("lemma 16",bad))))


if __name__ == "__main__":
    unittest.main()

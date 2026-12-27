"""L-CD-004-RF-Chain-Gap and L-CD-005-Sampling-Phase-Transition Std prerequisite lemma track, dependency isolation and claims."""
from datetime import datetime, timezone
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import activity
import ed_tasks as ed
import formal
import identity
import mw_check
from proof_projects import PRACTICE
from test_identity import issue


class ConjectureEdgesLab(unittest.TestCase):
    def test_routes_and_practice(self):
        self.assertEqual(list(ed.TASKS), [f"ED{i:02d}" for i in range(1, 17)])
        self.assertIn("ED01", PRACTICE)
        for key, row in ed.TASKS.items():
            src = ed.source(key, "skip")
            self.assertIn("#print axioms EdgesStd." + key, src)
            self.assertNotIn("sorry", src)
            self.assertNotIn("axiom ", src)
            self.assertTrue(all(k in ed.TASKS and k < key for k in row["related"]))
            msg = mw_check.payload(key, "grind")
            self.assertEqual(mw_check.parse(msg), (key, "grind"))
            with self.assertRaises(ValueError):
                mw_check.parse(dict(msg, body=msg["body"].replace("cd-v1", "mw-v1")))
        for bad in ["sorry", "admit", "native_decide", "exact sorryAx", "import Mathlib", "axiom fake : False"]:
            with self.assertRaises(ValueError):
                mw_check.payload("ED02", bad)
        with self.assertRaises(ValueError):
            mw_check.payload("ED17", "rfl")

    def test_attribution_and_duplicate(self):
        item = issue(8, 51, mw_check.payload("ED09", "grind"))
        reg = identity.Registry([item, dict(item, number=9)])
        with patch.object(mw_check, "run_lean", return_value={"status": "verified", "axioms": []}) as run:
            winners, recs = mw_check.ledger(reg.submissions, enabled=True)
            run.assert_called_once()
            self.assertEqual(run.call_args.args[1], ["EdgesStd.ED09"])
        self.assertEqual(winners["ED09"]["task"], ed.PROJECT)
        self.assertEqual(recs["9"]["status"], "duplicate")
        self.assertEqual(recs["9"]["first"], 8)

    def test_claims_and_chooser(self):
        self.assertNotIn(formal.choose(set(), {}, ed.PROJECT), PRACTICE)
        claim = formal.ProofClaim("ED16")
        data = dict(claim.payload("running"), id=202, user={"login": "researcher"},
                    issue_url="https://api.github.com/" + activity.THREAD,
                    updated_at=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        parsed = activity.decode(data)
        self.assertEqual((parsed["task"], parsed["seed"]), claim.key())
        for bad in ["lemma 0", "lemma 17", "seed 16", "case 1"]:
            self.assertIsNone(activity.decode(dict(data, body=data["body"].replace("lemma 16", bad))))


if __name__ == "__main__":
    unittest.main()

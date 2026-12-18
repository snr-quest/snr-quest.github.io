"""Test fixed research witnesses, official review checks and the published kit contract."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import research
from board import BASE, PILOT, REFERENCES, accepted, check_entry, leaderboard
from site_builder import build_site


def ref(task):
    return research.load_submission(ROOT/"problems"/task/"reference.json")


class ResearchTests(unittest.TestCase):
    def test_three_fixed_references(self):
        self.assertEqual(len(REFERENCES), 3)
        for task, row in REFERENCES.items():
            self.assertFalse(row["beats_reference"])
            self.assertTrue(row["meets_reference"])
            with self.assertRaisesRegex(ValueError, "Equivalent"):
                check_entry("user_01.json", ref(task))
        self.assertEqual(REFERENCES["array27-v1"]["positive_lags"], 251)
        labs = REFERENCES["labs451-v1"]
        self.assertEqual((labs["energy"], labs["psl"], labs["peak_shifts"]), (12625,21,[122,296]))
        code = REFERENCES["del16-v1"]
        self.assertEqual((code["size"],code["used_outputs"],code["deletion_cases"]), (226,6410,27120))

    def test_invalid_and_extra_fields(self):
        for task, (field, *_) in research.TASKS.items():
            obj = ref(task)
            for value in (True, [None], [], {}, "0"*450, [True], [1,1], [1.0], [65536]):
                with self.assertRaises(ValueError):
                    research.evaluate(dict(obj, **{field:value}))
            with self.assertRaises(ValueError):
                check_entry("user_01.json", dict(obj, score=1))
            with self.assertRaises(ValueError):
                check_entry("user_01.json", obj, "someoneelse")

    def test_arrays(self):
        trial = research.load_submission(ROOT/"problems/array27-v1/practice.json")
        with self.assertRaisesRegex(ValueError, r"45, 203"):
            check_entry("user_01.json", trial)
        obj = ref("array27-v1")
        with self.assertRaisesRegex(ValueError, "Equivalent"):
            check_entry("user_01.json", dict(obj, marks=[251-m for m in obj["marks"]]))
        with self.assertRaisesRegex(ValueError, "Practice"):
            check_entry("user_01.json", dict(obj, marks=list(range(27))))

    def test_sequences(self):
        obj = ref("labs451-v1")
        s = obj["sequence"]
        with self.assertRaisesRegex(ValueError, "Equivalent"):
            alt = "".join(str(int(c) ^ (k%2)) for k,c in enumerate(s[::-1]))
            check_entry("user_01.json", dict(obj, sequence=alt))
        self.assertEqual(research.evaluate(dict(obj, sequence="0"+s[1:]))["energy"], 14293)
        with self.assertRaisesRegex(ValueError, "Practice"):
            check_entry("user_01.json", dict(obj, sequence="0"*451))

    def test_codes(self):
        obj = ref("del16-v1")
        with self.assertRaisesRegex(ValueError, "both yield 00000000000000"):
            check_entry("user_01.json", dict(obj, words=[0,1]))
        with self.assertRaisesRegex(ValueError, "Practice"):
            check_entry("user_01.json", dict(obj, words=[0,65535]))
        # Distinct equal-size test case derived by a one-word exchange on kgrey's code.
        alt = [1096 if x==584 else x for x in obj["words"]]
        a = check_entry("alice_1.json", dict(obj, words=alt), "Alice")
        self.assertFalse(a["beats_reference"])
        self.assertEqual(a["size"],226)
        b = check_entry("bob_2.json", dict(obj, words=[65535-int(f"{x:016b}"[::-1],2) for x in alt]))
        with self.assertRaisesRegex(ValueError, "Equivalent"):
            leaderboard([a,b])

    def test_sort_direction(self):
        for task, (_,metric,sign,*_) in research.TASKS.items():
            from board import rank_key
            a,b = (dict(task=task, file="alice.json", **{metric:k}) for k in (100,101))
            self.assertEqual(rank_key(a)<rank_key(b),sign<0)

    def test_site_and_kits(self):
        rows = leaderboard(accepted())
        boards = {k:dict(repo="test/quest",task=k,baseline=v,entries=[r for r in rows if r["task"]==k])
                  for k,v in {**REFERENCES,PILOT:BASE}.items()}
        with tempfile.TemporaryDirectory() as temp:
            site = Path(temp)
            build_site(boards,site)
            self.assertEqual((site/"board.json").read_bytes(),(site/PILOT/"board.json").read_bytes())
            self.assertEqual(len(json.loads((site/"problems.json").read_bytes())["problems"]),4)
            for task in boards:
                self.assertIn(task+"/index.html",(site/"index.html").read_text(encoding="utf-8"))
                page = (site/task/"index.html").read_text(encoding="utf-8")
                self.assertIn("../"+task+".zip",page)
                self.assertNotIn("__TASK__",page)
                with ZipFile(site/(task+".zip")) as z:
                    self.assertEqual(json.loads(z.read("board.json")),boards[task])
                    self.assertIn("TASK.md",z.namelist())
                    self.assertEqual(json.loads(z.read("best.json"))["task"],task)
                    if task != PILOT:
                        self.assertEqual(research.evaluate(json.loads(z.read("reference.json"))),REFERENCES[task])
                        self.assertTrue(research.evaluate(json.loads(z.read("best.json")))["meets_reference"])


if __name__ == "__main__":
    unittest.main()

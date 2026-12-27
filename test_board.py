import cmath
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from board import BASE, check_entry, leaderboard
from score import load_submission, score
from verify import verify

GOOD = {"task": "pilot64-v1", "pilots": [-26, -15, 1, 4, 10, 19, 23, 26]}


class BoardTests(unittest.TestCase):
    def test_public_seed(self):
        example = check_entry("wjc1207_example.json", GOOD)
        self.assertTrue(example["example"])
        self.assertLessEqual(verify(GOOD), 5.01e-11)
        other = dict(GOOD, pilots=[-26,-15,1,4,7,10,19,26])
        with self.assertRaises(ValueError):
            check_entry("wjc1207_example.json", other)

    def test_reference(self):
        self.assertEqual(BASE["mu_worst"], .5411482162)
        self.assertEqual(BASE["mu_full"], .3816839984)
        e = check_entry("test_01.json", GOOD, "Test")
        self.assertEqual(e["mu_worst"], .5331380971)
        self.assertTrue(e["bonus"])

    def test_independent_fourier_columns(self):
        def direct(q):
            cols = [[cmath.exp(-2j * cmath.pi * i * k / 64) for k in q] for i in range(16)]
            return max(abs(sum(a.conjugate() * b for a, b in zip(cols[i], cols[j]))) / len(q)
                       for i in range(16) for j in range(i))
        ps = GOOD["pilots"]
        e = score(GOOD)
        self.assertEqual(e["mu_full"], round(direct(ps), 10))
        for lost in ps:
            expected = direct([k for k in ps if k != lost])
            self.assertEqual(e["mu_by_lost_tone"][str(lost)], round(expected, 10))

    def test_invalid_inputs(self):
        for obj in [dict(GOOD, points=0), dict(GOOD, task="pilot32-v1", pilots=list(range(1,7))),
                    dict(GOOD, pilots=BASE["pilots"]), {}, [], None]:
            with self.assertRaises(ValueError):
                check_entry("test_01.json", obj)
        for bad in [0, 27, -27, -26, True, "1", 2.0, None]:
            with self.assertRaises(ValueError):
                check_entry("test_01.json", dict(GOOD, pilots=GOOD["pilots"][:-1] + [bad]))

    def test_json_reader(self):
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "example.json"
            file.write_text(json.dumps(GOOD), encoding="utf-8-sig")
            self.assertEqual(load_submission(file), GOOD)
            for raw in [b'{"task":0,"task":1}', b' '*4097, b"bad", b"\xff"]:
                file.write_bytes(raw)
                with self.assertRaises(ValueError):
                    load_submission(file)

    def test_login_and_path(self):
        for name in ["other_01.json", "../test_01.json", "test_01.py", "test_01.json\n"]:
            with self.assertRaises(ValueError):
                check_entry(name, GOOD, "test")

    def test_ranking_and_duplicate(self):
        a = check_entry("one_a.json", GOOD)
        b = check_entry("two_a.json", dict(GOOD, pilots=[-26,-15,1,4,7,10,19,26]))
        self.assertEqual([r["user"] for r in leaderboard([a,b])], ["two","one"])
        self.assertFalse(b["bonus"])
        c = check_entry("three_a.json", dict(GOOD, pilots=GOOD["pilots"][::-1]))
        with self.assertRaises(ValueError):
            leaderboard([a,c])

    def test_atlas_auto_layout_and_overrides(self):
        import copy, math, roadmap
        cfg = roadmap.load_atlas_config()
        core = cfg["core"]
        margin = cfg["layout"]["margin"]
        for count in (1, 2, 5, 7, 8, 9):
            pts = roadmap.auto_positions(cfg["branches"]["recovery"], count, cfg["canvas"], core, cfg["layout"])
            self.assertEqual(len(pts), count)
            for x, y in pts:
                self.assertTrue(margin["x"] <= x <= cfg["canvas"]["width"] - margin["x"])
                self.assertTrue(margin["y"] <= y <= cfg["canvas"]["height"] - margin["y"])
                self.assertGreaterEqual(math.hypot(x - core["x"], y - core["y"]), core["radius"] + cfg["layout"]["core_clearance"] - 0.1)
        custom = copy.deepcopy(cfg)
        custom["branches"]["beams"]["positions"]["custom-x1"] = [99, 77]
        custom["extra_nodes"] = [dict(
            id="L-CD-099-Extra-Test", path="beams", page="formal/chains.html",
            title=["测试扩展", "Extra test"], why=["测试", "Test"], conjecture=True, formula="x = 1"
        )]
        sample_index = {"custom-x1": dict(
            code="C-MA-099-Custom", path="beams", page="audits/", title=["标题", "Title"], background=["背景", "Why"]
        )}
        atlas = roadmap.home_map(sample_index, {}, config=custom)
        beams = next(p for p in atlas if p["id"] == "beams")
        self.assertEqual(beams["projects"][0]["pos"], [99.0, 77.0])
        self.assertEqual(beams["conjectures"][0]["id"], "L-CD-099-Extra-Test")
        self.assertEqual(beams["conjectures"][0]["code"], "L-CD-099")
        self.assertEqual(len(beams["conjectures"][0]["pos"]), 2)


if __name__ == "__main__":
    unittest.main()

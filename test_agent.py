"""Test the public intake flow without network calls or writes to GitHub."""
from pathlib import Path
import json
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import board
import quest
from search import solve
from site_builder import build_site

EXAMPLE = {"task":"pilot64-v1","pilots":[-26,-15,1,4,7,10,19,26]}


def issue(candidate, number=2, user="Tester"):
    return dict(board.issue_payload(candidate),number=number,state="open",user={"login":user,"type":"User","id":71})


def alternate_code():
    # One neutral exchange in the public reference for regression testing.
    words = board.REFERENCES["del16-v1"]["words"]
    return dict(task="del16-v1",words=[1096 if x==584 else x for x in words])


class AgentTests(unittest.TestCase):
    def test_only_open_data_issues(self):
        active = issue(EXAMPLE)
        bad = [{**active,"state":"closed"},{**active,"pull_request":{}},
               {**active,"user":None},{**active,"user":{"login":"../outside"}},
               {**active,"title":"not a candidate"}, {**active,"body":None},
               {**active,"body":'{"task":"pilot64-v1","task":"pilot64-v1"}'},
               {**active,"body":active["body"]+" "*4096},{**active,"body":"{}"},
               {**active,"body":"["*1800+"]"*1800},issue(dict(EXAMPLE,score=0)),
               issue({"task":[]}), issue(dict(task="del16-v1",words=[1,0])),
               issue({"task":"unknown","code":"anything"})]
        for row in bad:
            self.assertEqual(board.with_issues([], [row])[0],[])
        rows,receipts = board.with_issues([],bad+[issue(EXAMPLE,99)])
        self.assertEqual(len(rows),1)
        self.assertEqual(receipts["99"]["status"],"verified")

    def test_same_rules_and_immutable_sources(self):
        a,b=alternate_code(),EXAMPLE
        original = board.accepted()
        cases = [issue(a,22), issue(b,21), issue(dict(a,words=a["words"][::-1]),23),
                 issue(dict(b,pilots=b["pilots"][::-1]),24),
                 issue(board.load_submission(ROOT/"submissions/wjc1207_example.json"),25)]
        rows,receipts = board.with_issues([],cases[:-1])
        self.assertEqual(len(rows),2)
        self.assertEqual([r["user"] for r in rows],["tester","tester"])
        self.assertEqual([receipts[str(n)]["status"] for n in range(21,25)],
                         ["verified","verified","duplicate","duplicate"])
        self.assertEqual(board.with_issues(original,[cases[-1]])[1]["25"]["status"],"duplicate")
        self.assertEqual(len(original),len(board.accepted()))
        self.assertEqual(board.with_issues([], [dict(cases[0],state="closed")])[0],[])

    def test_real_search(self):
        start=board.BASE
        candidate=solve(board.PILOT,start,{board.identity(start)},20261218,400)
        checked=board.check_entry("user_test.json",candidate)
        self.assertLess(checked["mu_worst"],start["mu_worst"])
        for task,base in board.REFERENCES.items():
            trial=solve(task,base,{board.identity(base)},4,30)
            if trial:
                self.assertEqual(trial["task"],task)
                self.assertNotEqual(board.identity(trial),board.identity(base))

    def test_auto_picker_and_direct_links(self):
        boards = {k:dict(repo=quest.REPO,task=k,baseline=v,entries=[])
                  for k,v in {**board.REFERENCES,board.PILOT:board.BASE}.items()}
        with tempfile.TemporaryDirectory() as tmp:
            site=Path(tmp)
            build_site(boards,site)
            catalog=json.loads((site/"problems.json").read_text(encoding="ascii"))
            self.assertIn("--task auto",(site/"join.txt").read_text(encoding="utf-8"))
            self.assertEqual(quest.SITE, "https://"+quest.REPO.split("/")[1]+"/")
            for path in site.rglob("*"):
                if path.suffix not in {".html", ".txt", ".md", ".json"}:
                    continue
                content=path.read_text(encoding="utf-8")
                self.assertNotIn("@SNR_",content,path)
                if path.suffix==".txt":
                    self.assertIn("https://github.com/"+quest.REPO+".git",content,path)
                    self.assertIn(quest.SITE,content,path)
                if path.suffix==".html":
                    self.assertIn(quest.SITE,content,path)
                    self.assertIn("https://github.com/"+quest.REPO,content,path)
            for item in catalog["problems"]:
                task=item["task"]
                self.assertIn("--task "+task,(site/item["join"]).read_text(encoding="utf-8"))
                self.assertIn(quest.SITE+item["join"],(site/item["page"]/"index.html").read_text(encoding="utf-8"))
                item["community_entries"]=int(task!="del16-v1")
            self.assertEqual(quest.pick_task(catalog,0),"del16-v1")

    def test_submit_once_and_verify(self):
        posts=[]
        def api(path,data=None,paginate=False):
            if path=="user":
                return {"login":"tester","type":"User","id":71}
            if paginate:
                return [posts]
            self.assertEqual(path,quest.ISSUES)
            self.assertEqual(json.loads(data["body"]),EXAMPLE)
            self.assertEqual(set(data),{"title","body"})
            posts.append(issue(EXAMPLE))
            return posts[-1]
        with patch("builtins.print"),patch.object(quest,"github",api),patch.object(board,"accepted",return_value=[]), \
                patch.object(quest,"public",side_effect=lambda path:board.with_issues([],posts)[1]):
            self.assertEqual(quest.submit(EXAMPLE,5)["status"],"verified")
            self.assertEqual(quest.submit(EXAMPLE,5)["status"],"duplicate")
            self.assertEqual(len(posts),1)
        self.assertEqual(quest.wait_for(2,"not-a-receipt",0),"pending")

    def test_no_write_default_and_fail_closed(self):
        with patch.object(quest,"github",side_effect=AssertionError("No GitHub writes")), \
                patch.object(quest,"snapshot",return_value=(board.BASE,[])):
            with tempfile.TemporaryDirectory() as tmp:
                file=Path(tmp)/"answer.json"
                args=SimpleNamespace(task=board.PILOT,seed=42,offline=False,submit=False,answer=file)
                file.write_text(json.dumps(EXAMPLE))
                self.assertEqual(quest.run(args)["status"],"eligible")
                args.submit=True
                file.write_text(json.dumps(dict(EXAMPLE,score=0)))
                self.assertEqual(quest.run(args)["status"],"ineligible")
                file.write_text(json.dumps(dict(EXAMPLE,pilots=board.BASE["pilots"])))
                self.assertEqual(quest.run(args)["status"],"duplicate")

    def test_personal_improvement_gate(self):
        existing = board.check_entry("tester_01.json",EXAMPLE)
        existing["owner_id"]=71
        other = dict(EXAMPLE,pilots=[-26,-15,1,4,10,19,23,26])
        with patch.object(quest,"inbox",return_value=[]), \
                patch.object(board,"accepted",return_value=[existing]), \
                patch.object(quest,"github",return_value={"login":"tester","id":71,"type":"User"}) as api:
            self.assertEqual(quest.submit(other,1)["status"],"no_personal_improvement")
            api.assert_called_once_with("user")


if __name__=="__main__":
    unittest.main()

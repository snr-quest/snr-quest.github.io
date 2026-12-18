"""Offline tests of GitHub comment leases, bounded search and verified contributions."""
from datetime import datetime, timezone
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import activity
import board
from desk import summarize
import quest
from search import solve

TASK = "labs451-v1"
NOW = 1800000000
BODY = f"SNRQ1 | {TASK} | seed 42 | 0/100 | running"


def comment(n=20, age=0, body=BODY):
    stamp = datetime.fromtimestamp(NOW-age,timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return dict(id=n,body=body,user=dict(login="Tester"),updated_at=stamp,
                issue_url="https://api.github.com/"+activity.THREAD)


class DeskTests(unittest.TestCase):
    def test_strict_format(self):
        self.assertEqual(activity.decode(comment())["user"],"tester")
        for bad in (None,{},dict(comment(),user=None),dict(comment(),issue_url="other"),
                    dict(comment(),id=True),dict(comment(),updated_at="today"),
                    dict(comment(),user=dict(login="<invalid>")),comment(body=BODY+"\n"),
                    comment(body=BODY.replace("42","4294967296")),
                    comment(body=BODY.replace("100","500001")),
                    comment(body=BODY.replace("0/100","101/100")),
                    comment(body=BODY.replace("running","finished"))):
            self.assertIsNone(activity.decode(bad))

    def test_claims(self):
        def api(path,paginate):
            self.assertTrue(paginate)
            self.assertIn("since=",path)
            return [[comment(25),comment(1,age=300),comment(2,age=-31)],
                    [comment(9,body=BODY.replace("running","released")),comment(20,age=299)]]
        claims=activity.active(api,NOW)
        self.assertEqual(list(claims),[(TASK,42)])
        self.assertEqual(claims[(TASK,42)]["id"],20)
        catalog=dict(problems=[dict(task=TASK,kind="research",community_entries=0),
                               dict(task="del16-v1",kind="research",community_entries=2)])
        self.assertEqual(quest.pick_task(catalog,3,claims),"del16-v1")

    @patch("builtins.print")
    @patch("activity.time.time",return_value=NOW)
    def test_one_comment_per_run(self,*_):
        writes=[]
        def api(path,data=None,paginate=False,method="POST"):
            if paginate:
                return [writes[-1:]]
            expected=activity.THREAD+"/comments" if not writes else activity.ISSUES+"/comments/20"
            self.assertEqual(path,expected)
            self.assertEqual(method,"PATCH" if writes else "POST")
            self.assertEqual(list(data),["body"])
            writes.append(comment(body=data["body"]))
            return writes[-1]
        lease=activity.Reservation(api,TASK,42,100)
        with patch("activity.time.monotonic",return_value=0) as clock:
            lease.acquire()
            with self.assertRaises(ValueError):
                activity.Reservation(api,TASK,42,100).acquire()
            clock.return_value=59
            lease.progress(35)
            self.assertEqual(len(writes),1)
            clock.return_value=60
            lease.progress(40)
            self.assertIn("40/100",writes[-1]["body"])
            lease.progress(100)
            lease.update("checking")
            lease.close(True)
        self.assertEqual([activity.decode(r)["state"] for r in writes],
                         ["running","running","checking","finished"])
        self.assertFalse(activity.active(api,NOW))

    @patch("builtins.print")
    @patch("activity.time.time",return_value=NOW)
    def test_conflict_and_interrupt_release_only_own_id(self,*_):
        args=SimpleNamespace(track=True,task=TASK,offline=False,answer=None,seed=42,trials=100)
        for race in (True,False):
            writes=[]
            def api(path,data=None,paginate=False,method="POST"):
                if paginate:
                    return [[comment(12)] if race and writes else []]
                writes.append((path,data["body"]))
                return comment(body=data["body"])
            with patch.object(quest,"github",api),patch.object(quest,"attempt",side_effect=KeyboardInterrupt):
                with self.assertRaises(ValueError if race else KeyboardInterrupt):
                    quest.run(args)
            self.assertEqual(len(writes),2)
            self.assertEqual(writes[1],(activity.ISSUES+"/comments/20",BODY.replace("running","released")))

    @patch("activity.time.sleep")
    def test_transient_failure_retries_same_update_only(self,sleep):
        attempts=[]
        def api(path,data,method):
            attempts.append((path,data,method))
            if len(attempts)==1:
                raise ValueError("Connection lost")
            return comment(body=data["body"])
        lease=activity.Reservation(api,TASK,42,100)
        lease.ident,lease.user,lease.done=20,"tester",100
        lease.close(True)
        self.assertIsNone(lease.warning)
        self.assertEqual(attempts,[(activity.ISSUES+"/comments/20",lease.payload("finished"),"PATCH")]*2)
        sleep.assert_called_once_with(2)

    def test_progress_does_not_change_search(self):
        for task,base in {**board.REFERENCES,board.PILOT:board.BASE}.items():
            seen=[]
            self.assertEqual(solve(task,base,set(),123,25,seen.append),solve(task,base,set(),123,25))
            self.assertEqual(seen,list(range(1,26)))

    def test_credits_best_per_person_per_task(self):
        boards={k:dict(repo=activity.REPO,baseline=v,entries=[])
                for k,v in {**board.REFERENCES,board.PILOT:board.BASE}.items()}
        boards[board.PILOT]["entries"]=[dict(example=True),dict(example=False,user="a",mu_worst=.5,issue=4)]
        boards[TASK]["entries"]=[dict(example=False,user="a",energy=12621,issue=5),
                                 dict(example=False,user="a",energy=12625,issue=6),
                                 dict(example=False,user="b",energy=12625,file="b_1.json")]
        boards["del16-v1"]["entries"]=[dict(example=False,user="c",size=226,issue=7)]
        report=summarize(boards,[comment(),comment(body="other")])
        self.assertEqual(report["total"],5)
        self.assertEqual(len(report["activity"]),1)
        self.assertEqual([(p["user"],p["rank"],p["points"]) for p in report["ranking"]],
                         [("a",1,105),("b",2,25),("c",2,25)])
        self.assertEqual(report["ranking"][0]["awards"][0]["source"],"issues/5")
        self.assertEqual(report["ranking"][1]["awards"][0]["source"],"blob/main/submissions/b_1.json")
        self.assertEqual([p["task"] for p in report["problems"] if p["reached"]],[TASK,board.PILOT])
        boards[TASK]["entries"].pop(0)
        self.assertEqual(summarize(boards)["ranking"][0]["points"],30)


if __name__=="__main__":
    unittest.main()

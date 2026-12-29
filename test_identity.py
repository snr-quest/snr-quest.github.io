"""Replay the public account protocol using fabricated GitHub API responses only."""
import json
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import account
import board
import desk
import identity as auth
import quest
from test_agent import EXAMPLE

ADMIN=auth.ROLE_ADMINS[0]


def user(uid):
    return dict(id=uid,login=f"user{uid}",type="User")


def issue(n,uid,data):
    return dict(number=n,user=user(uid),state="open",**data)


def action(n,uid,command,**fields):
    return issue(n,uid,auth.payload(command,fields))


def request(n,uid,role="maintainer"):
    return action(n,uid,"request",role=role)


def approve(n,uid,req,subject,role="maintainer"):
    return action(n,uid,"approve",request=req,subject=subject,role=role)


def build(items):
    reg=auth.Registry(items)
    rows,receipts=board.with_issues([],reg.submissions)
    book=reg.finish(receipts)
    return rows,book,receipts


class Accounts(unittest.TestCase):
    def test_public_device_records(self):
        row=action(1,90,"device",key="f"*64)
        records=[row,dict(row,number=2,state="closed"),dict(row,number=3,user=None),
                 action(4,88,"device",key="bad")]
        _,book,receipts=build(records)
        self.assertEqual(book["devices"],[dict(owner_id=90,issue=1,key="f"*64)])
        self.assertEqual(receipts["1"]["status"],"bound")
        self.assertEqual(receipts["4"]["status"],"invalid")
        by_id={u["id"]:u for u in book["users"]}
        self.assertEqual(by_id[ADMIN],dict(id=ADMIN,user="wjc1207",role="maintainer"))
        self.assertEqual(by_id[90]["role"],"researcher")

    def test_login_is_not_authority(self):
        self.assertEqual(auth.PERMISSIONS["visitor"],())
        for uid in [True,-3,2**53,"23",None]:
            with self.assertRaises(ValueError):
                auth.actor(user(uid))
        reg=auth.Registry([request(1,21),dict(request(2,22),user=dict(user(22),type="Bot")),
                           dict(request(3,23),user={"login":"wjc1207"}),dict(request(4,24),pull_request={}),
                           dict(approve(5,25,1,21),user=dict(user(25),login="wjc1207")),
                           dict(request(6,26),body='{"role":"maintainer","owner_id":21}'),
                           dict(request(7,27),body='{"role":"reviewer","role":"maintainer"}'),
                           dict(request(8,28),title="SNR Account | propose")])
        self.assertEqual(list(reg.requests),[1])
        self.assertEqual(reg.receipts["5"]["status"],"forbidden")
        for key in ("2","3","6","7","8"):
            self.assertEqual(reg.receipts[key]["status"],"invalid")
        self.assertTrue(reg.can(21,"register_agent"))
        self.assertTrue(reg.can(21,"verify"))
        self.assertTrue(reg.can(21,"submit"))
        for permission in ("decide_role","review","propose"):
            self.assertFalse(reg.can(21,permission))
        self.assertFalse(reg.can(22,"submit"))

    def test_role_chain_request_binding_and_revocation(self):
        records=[request(1,ADMIN,"maintainer"),approve(2,ADMIN,1,ADMIN,"maintainer"),
                 request(3,8,"maintainer"),approve(4,8,3,8,"maintainer"),approve(5,ADMIN,3,8,"reviewer"),
                 approve(6,ADMIN,3,9,"maintainer"),approve(7,ADMIN,3,8,"maintainer"),
                 action(8,8,"invite",subject=11,role="planner"),action(9,11,"accept",invitation=8,role="planner"),request(10,14),approve(11,11,10,14)]
        reg=auth.Registry(records[::-1])
        self.assertEqual(reg.receipts["1"]["status"],"already_granted")
        self.assertEqual(reg.receipts["2"]["status"],"stale")
        for permission in ("review","propose","publish","decide_role"):
            self.assertTrue(reg.can(ADMIN,permission))
        with patch.object(auth,"ROLE_ADMINS",(77,)):
            self_reg=auth.Registry([request(1,77,"maintainer"),approve(2,77,1,77,"maintainer")])
            self.assertEqual(self_reg.receipts["2"]["status"],"self_review")
        self.assertEqual(reg.receipts["4"]["status"],"forbidden")
        for key in ("5","6"):
            self.assertEqual(reg.receipts[key]["status"],"stale")
        self.assertTrue(reg.can(8,"decide_role"))
        self.assertTrue(reg.can(11,"review"))
        self.assertFalse(reg.can(11,"decide_role"))
        self.assertFalse(reg.can(14,"review"))
        for n in (3,7):
            reg=auth.Registry([dict(x,state="closed") if x["number"]==n else x for x in records])
            self.assertFalse(reg.can(8,"decide_role"))
            self.assertFalse(reg.can(11,"review"))

    def test_decision_is_single_use(self):
        reg=auth.Registry([approve(1,ADMIN,3,21),request(3,21),request(4,21),
            action(5,ADMIN,"decline",role="maintainer",request=3,subject=21),
            approve(6,ADMIN,3,21),request(7,21)])
        self.assertEqual([reg.receipts[str(n)]["status"] for n in [1,3,4,5,6,7]],
                         ["stale","declined","duplicate","declined","stale","pending"])
        self.assertFalse(reg.can(21,"review"))

    def test_agent_identity_and_points(self):
        a=action(1,10,"agent",name="Wave-1",model="local v2")
        b=action(2,10,"agent",name="wave-1",model="new")
        c=action(3,10,"agent",name="wave-2",model="v3")
        reg=auth.Registry([a,b,c])
        data=board.issue_payload(EXAMPLE)
        with self.assertRaises(ValueError):
            auth.with_agent(data,1,12,reg)
        body=auth.with_agent(data,1,10,reg)
        alt=board.issue_payload(dict(EXAMPLE,pilots=[-17,-14,-5,-2,2,16,23,26]))
        tree_msg=dict(title="SNR Tree | tree-v1 | CD-005-SL | "+"a"*20,body="{}")
        tree_tagged=auth.with_agent(tree_msg,1,10,reg)
        self.assertEqual(auth.Registry([a,issue(2,10,tree_tagged)]).submissions[0]["title"],tree_msg["title"])
        records=[a,b,c,issue(4,12,body),issue(5,10,body),
                 dict(issue(6,10,auth.with_agent(alt,3,10,reg)),user=dict(user(10),login="Renamed")),
                 action(7,10,"agent",name="X",model="<script>"),action(8,12,"agent",name="Wave-1",model="M")]
        rows,book,receipts=build(records)
        self.assertEqual([r["agent"] for r in book["results"]],[1,3])
        self.assertEqual([receipts[k]["status"] for k in ("2","4","7","8")],
                         ["duplicate","invalid","invalid","registered"])
        report=desk.summarize({board.PILOT:dict(entries=rows,baseline=board.BASE,repo=quest.REPO)})
        self.assertEqual(len(report["ranking"]),1)
        self.assertEqual(report["ranking"][0]["points"],5)
        self.assertEqual(build(records[2:])[2]["5"]["status"],"invalid")

    def test_independent_checks(self):
        post=issue(1,10,board.issue_payload(EXAMPLE))
        records=[post,action(2,ADMIN,"invite",subject=11,role="planner"),action(3,11,"accept",invitation=2,role="planner")]
        result=build(records)[1]["results"][0]
        proof=account.reproduce(result)
        ref=dict(issue=1,digest=proof["digest"],decision="confirm")
        records.extend([action(4,10,"verify",**proof),action(5,12,"verify",**dict(proof,value=9)),
                  action(6,12,"verify",**dict(proof,digest="0"*20)),action(7,12,"review",**ref),
                  action(8,12,"verify",**proof),action(9,12,"verify",**proof),
                  action(10,11,"review",**ref),action(11,11,"review",**ref),
                  action(12,ADMIN,"invite",subject=10,role="planner"),action(13,10,"accept",invitation=12,role="planner"),action(14,10,"review",**ref)])
        rows,book,receipts=build(records)
        self.assertEqual(len(rows),1)
        self.assertEqual([receipts[str(k)]["status"] for k in (4,5,6,7,8,9,10,11,14)],
                         ["self_review","mismatch","stale","forbidden","reproduced","duplicate",
                          "reviewed","duplicate","self_review"])
        self.assertEqual(len(book["results"][0]["reviews"]),1)
        self.assertEqual(len(book["results"][0]["verifications"]),1)
        self.assertEqual(build(records[1:])[2]["8"]["status"],"stale")
        admin_post=issue(20,ADMIN,board.issue_payload(dict(EXAMPLE,pilots=[-17,-14,-5,-2,2,16,23,26])))
        admin_result=build([admin_post])[1]["results"][0]
        admin_proof=account.reproduce(admin_result)
        admin_ref=dict(issue=20,digest=admin_proof["digest"],decision="confirm")
        _,_,admin_receipts=build([admin_post,action(21,ADMIN,"verify",**admin_proof),
                                  action(22,ADMIN,"review",**admin_ref)])
        self.assertEqual(admin_receipts["21"]["status"],"self_review")
        self.assertEqual(admin_receipts["22"]["status"],"self_review")
        with self.assertRaises(ValueError):
            account.reproduce(dict(result,value=3))

    def test_pr_author_bound_to_account(self):
        file="alice_ok.json"
        obj=dict(EXAMPLE,github_id=123)
        self.assertEqual(board.file_entry(file,obj,"Alice","123")["owner_id"],123)
        for data,login,uid in [(obj,"Bob","123"),(obj,"alice","99"),(EXAMPLE,"alice","123"),
                               (dict(obj,github_id=True),"alice","1")]:
            with self.assertRaises(ValueError):
                board.file_entry(file,data,login,uid)

    def test_cli_defaults_to_read_only(self):
        records=[issue(1,10,board.issue_payload(EXAMPLE))]
        book=dict(build(records)[1],repo=quest.REPO)
        with patch.object(quest,"registry",side_effect=lambda:auth.Registry(records)),patch.object(
                quest,"github",return_value=user(11)) as api,patch.object(quest,"public",return_value=book):
            for args in [dict(action="register",name="bob",model="v1"),
                         dict(action="request",role="maintainer"),dict(action="verify",issue=1)]:
                out=account.run(SimpleNamespace(**args,publish=False))
                self.assertEqual(out["status"],"preview")
            api.return_value=user(10)
            self.assertEqual(account.run(SimpleNamespace(action="verify",issue=1,publish=False))["status"],"self_check")
            with self.assertRaises(ValueError):
                account.run(SimpleNamespace(action="verify",issue=1,publish=True))
            self.assertTrue(all(call.args==("user",) and not call.kwargs for call in api.call_args_list))

    def test_submission_rate_limit(self):
        p=board.issue_payload(EXAMPLE)
        alt=board.issue_payload(dict(EXAMPLE,pilots=[-17,-14,-5,-2,2,16,23,26]))
        # Issues <= 117 are grandfathered, while > 117 enforce 60s cooldown per user.
        burst_old=[dict(issue(103,10,p),created_at="2026-12-28T08:04:06Z"),
                   dict(issue(104,10,alt),created_at="2026-12-28T08:04:13Z")]
        reg_old=auth.Registry(burst_old)
        self.assertEqual([i["number"] for i in reg_old.submissions],[103,104])
        records=[
            dict(issue(120,10,p),created_at="2026-12-29T10:00:00Z"),
            dict(issue(121,10,alt),created_at="2026-12-29T10:00:25Z"),
            dict(issue(122,11,alt),created_at="2026-12-29T10:00:30Z"),
            dict(issue(123,10,alt),created_at="2026-12-29T10:00:55Z"),
            dict(issue(124,10,alt),created_at="2026-12-29T10:01:05Z"),
            dict(action(125,10,"device",key="a"*64),created_at="2026-12-29T10:01:10Z"),
        ]
        reg=auth.Registry(records)
        self.assertEqual([i["number"] for i in reg.submissions],[120,122,124])
        self.assertEqual(reg.receipts["121"]["status"],"rate_limited")
        self.assertEqual(reg.receipts["123"]["status"],"rate_limited")
        self.assertEqual(reg.receipts["125"]["status"],"bound")


if __name__=="__main__":
    unittest.main()

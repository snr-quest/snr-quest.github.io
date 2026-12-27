"""Synthetic GitHub records and a local bare remote, never a public write."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
from test_identity import issue,action,ADMIN,approve,request
from identity import Registry
from workshop import PREFIX, LIMITS, sealed
import workshop_archive as archive

SPEC = dict(title="Near field", question="Which array?", impact="Localization error",
            assumptions="Same aperture", verification="Evaluate on common field",
            sources="Protocol", change="First design",stage="review")
TARGET = "crb-design-v2"


def event(n,u,kind,**data):
    return issue(n,u,dict(title=PREFIX+kind,body=json.dumps(data)))


def grant(n,u,role="planner"):
    return [action(n,ADMIN,"invite",subject=u,role=role),
            action(n+1,u,"accept",invitation=n,role=role)]


def roles():
    return [*grant(1,11),*grant(3,12),
            request(7,13,"maintainer"),approve(8,ADMIN,7,13,"maintainer"),
            *grant(9,14)]


def records():
    return roles()+[event(11,14,"suggest",target=TARGET,text="Compare performance"),
                    event(12,11,"draft",target=TARGET,suggestion=11,**SPEC)]


def thread(rows):
    return Registry(rows).workshop.export()["threads"][0]


def ref(rows):
    return dict(issue=12,digest=thread(rows)["versions"][-1]["digest"])


def vote(n,u,rows,decision="approve"):
    return event(n,u,"review",**ref(rows),decision=decision,reason="Details")


def publish(n,u,rows):
    return event(n,u,"publish",**ref(rows),approval=thread(rows)["approval"])


def statuses(rows,*nums):
    reg=Registry(rows[::-1])
    return [reg.receipts[str(n)]["status"] for n in nums]


class WorkshopTests(unittest.TestCase):
    def test_invitations(self):
        rows=roles()+[request(11,15,"planner"),request(12,15,"curator"),
            action(13,15,"invite",subject=16,role="planner"),
            action(14,ADMIN,"invite",subject=ADMIN,role="planner"),
            action(15,13,"invite",subject=17,role="planner"),
            action(16,18,"accept",invitation=15,role="planner"),
            action(17,17,"accept",invitation=15,role="reviewer"),
            action(18,17,"accept",invitation=15,role="planner"),
            action(19,17,"accept",invitation=15,role="planner")]
        self.assertEqual(statuses(rows,*range(11,20)),["invalid","invalid","forbidden","self_review",
            "accepted","forbidden","stale","accepted","duplicate"])
        reg=Registry(rows)
        self.assertTrue(reg.can(11,"review") and reg.can(11,"propose"))
        self.assertTrue(reg.can(12,"propose") and reg.can(17,"review"))
        self.assertEqual(reg.users[17]["role"],"planner")
        self.assertFalse(reg.can(11,"publish") or reg.can(12,"decide_role"))
        self.assertTrue(reg.can(17,"propose"))
        for n in [7,8,15,18]:
            self.assertFalse(Registry([r for r in rows[:-1] if r["number"]!=n]).can(17,"propose"))

    def test_paired_legacy_invitations(self):
        old=[action(37,ADMIN,"invite",subject=23,role="curator"),
             action(38,ADMIN,"invite",subject=23,role="reviewer")]
        for ref_id in (37,38):
            accept=action(39,23,"accept",invitation=ref_id,role="planner")
            self.assertFalse(Registry(old).can(23,"review"))
            for row in old:
                self.assertFalse(Registry([row,accept]).can(23,"propose"))
            reg=Registry(old+[accept])
            self.assertEqual(len(reg.invites),1)
            self.assertEqual(reg.invites[37]["linked_issue"],38)
            self.assertEqual(reg.users[23]["role"],"planner")
            self.assertTrue(reg.can(23,"review") and reg.can(23,"propose"))
            self.assertEqual(statuses(old+[accept],37,38,39),["accepted"]*3)
        self.assertFalse(Registry(old[:1]+[action(38,ADMIN,"invite",subject=24,role="reviewer")]).invites)
        self.assertFalse(Registry(roles()+old[:1]+[action(38,13,"invite",subject=23,role="reviewer")]).invites.get(37))
        self.assertEqual(statuses(old+[action(39,24,"accept",invitation=37,role="planner"),
            action(40,ADMIN,"invite",subject=22,role="reviewer"),
            action(41,ADMIN,"invite",subject=23,role="planner")],39,40,41),
            ["forbidden","invalid","duplicate"])

    def test_planner_recusal_covers_past_authors_and_revisions(self):
        rows=records()+grant(13,16)
        rows.append(event(15,16,"revise",**ref(rows),**dict(SPEC,change="New comparison")))
        rows.extend([vote(16,11,rows),vote(17,16,rows),vote(18,14,rows),vote(19,12,rows)])
        self.assertEqual(statuses(rows,16,17,18,19),["conflict","conflict","conflict","reviewed"])
        self.assertEqual(thread(rows)["status"],"ready")
        # Authorship only excludes reviews within that particular thread.
        rows.append(event(20,12,"draft",target="new",suggestion=0,**SPEC))
        other=Registry(rows).workshop.export()["threads"][1]
        rows.append(event(21,11,"review",issue=20,digest=other["versions"][0]["digest"],
                          decision="approve",reason="Independent review"))
        self.assertEqual(statuses(rows,21),["reviewed"])

    def test_schema_and_draft(self):
        base=roles()
        def draft(n,u=11,**kw):
            return event(n,u,"draft",**dict(dict(SPEC,target="new",suggestion=0),**kw))
        rows=base+[draft(11,stage="draft"),draft(12,18),draft(13,ADMIN),draft(14,target="unknown"),
                   draft(15,owner_id=2),draft(16,suggestion=1),draft(17,title="a"*(LIMITS["title"]+1)),
                   draft(18,question=" "),dict(draft(19),body='{"a":1,"a":1}')]
        self.assertEqual(statuses(rows,*range(11,20)),["drafted","forbidden","awaiting_review",
            "invalid","invalid","stale","invalid","invalid","invalid"])
        admin_thread=Registry(rows).workshop.export()["threads"][1]
        admin_ver=dict(issue=13,digest=admin_thread["versions"][-1]["digest"])
        self.assertEqual(statuses(rows+[
            event(22,ADMIN,"review",**admin_ver,decision="approve",reason="Self"),
            event(23,12,"review",**admin_ver,decision="approve",reason="OK"),
        ],22),["conflict"])
        admin_ready=rows+[event(23,12,"review",**admin_ver,decision="approve",reason="OK")]
        self.assertEqual(statuses(admin_ready+[
            event(24,ADMIN,"publish",**admin_ver,approval=Registry(admin_ready).workshop.export()["threads"][1]["approval"])
        ],24),["conflict"])
        draft_ref=dict(issue=11,digest=ref(rows)["digest"])
        rows += [event(20,12,"review",decision="approve",reason="OK",**draft_ref),
                 event(21,11,"revise",**draft_ref,**SPEC)]
        self.assertEqual(statuses(rows,20,21),["not_ready","awaiting_review"])

    def test_review_binding(self):
        rows=records()
        rows += [vote(13,11,rows),vote(14,14,rows),vote(15,20,rows),publish(16,13,rows),
                 vote(17,12,rows),vote(18,12,rows)]
        self.assertEqual(statuses(rows,*range(13,19)),["conflict","conflict","forbidden",
            "not_ready","reviewed","conflict"])
        self.assertEqual(thread(rows)["status"],"ready")
        release=publish(19,13,rows)
        for n in (11,12,17):
            changed=[dict(r,body=r["body"].replace("Compare performance","New suggestion")
                .replace("Near field","New title").replace("Details","Different vote"))
                if r["number"]==n else r for r in rows]
            self.assertIn(statuses(changed+[release],19)[0],("stale","not_ready"))
        rows += [event(20,11,"revise",**ref(rows),**dict(SPEC,change="Update")),
                 publish(21,13,rows),vote(22,12,rows)]
        self.assertEqual(statuses(rows,20,21,22),["awaiting_review","stale","stale"])
        self.assertEqual(thread(rows)["status"],"review")

    def test_changes_and_publisher(self):
        rows=records()
        rows += [vote(13,12,rows),vote(14,13,rows,"changes")]
        self.assertEqual(thread(rows)["status"],"changes")
        rows += [publish(15,13,rows),request(16,15,"maintainer"),approve(17,ADMIN,16,15,"maintainer"),
                 publish(18,15,rows)]
        self.assertEqual(statuses(rows,15,18),["conflict","not_ready"])
        self.assertNotIn("publication",thread(rows))

    def test_released_history(self):
        rows=records()
        rows.append(vote(13,12,rows))
        rows.append(publish(14,13,rows))
        snapshots=sealed(Registry(rows).workshop.export())
        self.assertEqual(len(snapshots),1)
        saved=json.loads(json.dumps(snapshots))
        self.assertEqual(sealed(Registry([],snapshots).workshop.export()),saved)
        more=roles()+[event(15,11,"revise",**ref(rows),**dict(SPEC,title="Second"))]
        reg=Registry(more,snapshots)
        book=reg.workshop.export()
        self.assertEqual(book["threads"][0]["status"],"review")
        self.assertEqual(len(book["threads"][0]["versions"]),2)
        self.assertEqual(sealed(book),saved)
        self.assertEqual(snapshots,saved)
        self.assertEqual(reg.submissions,[])
        self.assertEqual(reg.finish({})["results"],[])
        self.assertEqual(sealed(Registry(rows,snapshots).workshop.export()),saved)
        full=rows+[more[-1]]
        full.append(vote(16,12,full))
        full.append(publish(17,13,full))
        versions=sealed(Registry(full,snapshots).workshop.export())[0]["versions"]
        self.assertEqual([v["publication"]["issue"] for v in versions],[14,17])
        self.assertEqual(versions[0],saved[0]["versions"][0])

    def test_local_archive_branch(self):
        cwd=Path.cwd()
        with tempfile.TemporaryDirectory() as tmp:
            try:
                os.chdir(tmp)
                for args in [["init","-q","--bare","remote.git"],["init","-q","repo"],
                             ["-C","repo","remote","add","origin","../remote.git"]]:
                    subprocess.run(["git",*args],check=True)
                os.chdir("repo")
                self.assertEqual(archive.current(),("",[]))
                archive.store("",[{"text":"中文"}])
                parent,data=archive.current()
                self.assertEqual(data,[{"text":"中文"}])
                archive.store(parent,data+[{"new":2}])
                self.assertEqual(len(archive.current()[1]),2)
                self.assertEqual(archive.git("ls-tree","--name-only",archive.REF.replace("heads","remotes/origin")),b"releases.json")
            finally:
                os.chdir(cwd)


if __name__=="__main__":
    unittest.main()

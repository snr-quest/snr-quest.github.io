"""Untrusted records and CLI behavior, with no requests, writes or external compiler."""
import json
import os
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from datetime import datetime, timezone

sys.path.insert(0,str(Path(__file__).resolve().parent))
import activity
import formal
import identity
import mw_check as check
from mw_tasks import PROJECT,TASKS,source
import quest
import site_builder

USER=dict(id=32,type="User",login="Alice")


def row(n,body="rfl",id="MW01",user=USER):
    return dict(check.payload(id,body),number=n,state="open",user=user)


def replay(items,enabled=True):
    reg=identity.Registry(items)
    records=reg.submissions
    winners,receipts=check.ledger(records,enabled)
    receipts.update(reg.receipts)
    return winners,receipts


class ProofTests(unittest.TestCase):
    def test_statements(self):
        self.assertEqual(len(TASKS),18)
        for key,rowdata in TASKS.items():
            self.assertTrue(rowdata["statement"].startswith("theorem "+key+" "))
            self.assertTrue(rowdata["statement"].endswith(":= by"))
            self.assertTrue(all(other in TASKS and other<key for other in rowdata["related"]))
            lean=source(key,"skip")
            self.assertIn("#print axioms Microwave."+key,lean)
            self.assertNotIn("sorry",lean)
            self.assertNotIn("axiom ",lean)

    def test_proof_policy(self):
        for script in ("sorry","admit","exact sorry","by native_decide","exact unsafeCast h",
                       "rfl\n#eval 1","rfl\nend Microwave","run_tac foo","set_option trace true",
                       "have h := by admit","import Std","grind -- note","exact /- note -/ h",
                       "exact (by native_decide)","rfl\naxiom a : False","intro x\r#check x",
                       "rfl\n"+"  skip\n"*81,"rfl\t","rfl"*2000,"",1):
            with self.assertRaises(ValueError,msg=str(script)[:24]):
                check.clean(script)
        for script in ("intro x z","rw [← h]","rcases h with ⟨w, v, h1, h2⟩",
                       "have h1 := Rat.mul_div_cancel hd","simp only [feedback, act] at h\n  grind"):
            self.assertEqual(check.clean(script),script)
        with self.assertRaises(ValueError):
            check.payload("MW99","rfl")

    def test_axioms_are_checked_even_on_success(self):
        prefix="'Microwave.MW01' depends on axioms: "
        self.assertEqual(check.axiom_report(prefix+"[propext, Quot.sound]","Microwave.MW01"),
                         ["Quot.sound","propext"])
        self.assertEqual(check.axiom_report("'T' does not depend on any axioms","T"),[])
        for bad in [prefix+"[sorryAx]",prefix+"[propext, x]",prefix+"[Lean.trustCompiler]",
                    prefix+"[propext]\n"+prefix+"[propext]","", "'Other' depends on axioms: [propext]"]:
            self.assertIsNone(check.axiom_report(bad,"Microwave.MW01"))

    def test_open_issues_and_ownership(self):
        first=row(10)
        bad=[dict(first,state="closed"),dict(first,number=11,user=dict(USER,type="Bot")),
             dict(first,number=12,pull_request={}),dict(first,number=13,body='{"proof":"rfl"}'),
             dict(first,number=14,body=first["body"].replace("rfl","grind")),
             dict(first,number=15,body=first["body"].replace("{",'{"id":"MW02",')),
             dict(first,number=16,body='{"id":[],"proof":"rfl","project":"mw-v1"}'),
             dict(first,number=17,title="SNR Agent #1 | "+first["title"])]
        with patch.object(check,"verify") as call:
            winners,receipts=replay(bad)
            call.assert_not_called()
        self.assertEqual(winners,{})
        self.assertEqual(set(receipts),{"11","13","14","15","16","17"})
        self.assertTrue(all(r["status"]=="invalid" for r in receipts.values()))

    def test_first_valid_proof_and_withdrawal(self):
        agent=dict(identity.payload("agent",{"name":"a","model":"local"}),
                   number=1,user=USER,state="open")
        tagged=row(3)
        tagged["title"]="SNR Agent #1 | "+tagged["title"]
        sample=[row(4),agent,tagged,row(2)]
        with patch.object(check,"verify",side_effect=[dict(status="rejected"),
                dict(status="verified",axioms=["propext"])]) as call:
            winners,receipts=replay(sample)
            self.assertEqual(call.call_count,2)
        self.assertEqual(receipts["2"]["status"],"rejected")
        self.assertEqual(receipts["4"]["first"],3)
        self.assertEqual(winners["MW01"]["agent"],1)
        self.assertEqual(winners["MW01"]["owner_id"],32)
        with patch.object(check,"verify",return_value=dict(status="verified",axioms=[])):
            self.assertEqual(replay([row(4),dict(tagged,state="closed")])[0]["MW01"]["issue"],4)
        with patch.object(check,"verify") as call:
            self.assertEqual(replay([row(4)],False)[1]["4"]["status"],"pending")
            call.assert_not_called()

    def test_activity_and_claims(self):
        key="MW03"
        claim=formal.ProofClaim(key)
        item=dict(claim.payload("running"),id=434,user=USER,updated_at=datetime.now(timezone.utc).strftime(
            "%Y-%m-%dT%H:%M:%SZ"),issue_url="https://api.github.com/"+activity.THREAD)
        self.assertEqual(activity.decode(item)["seed"],key)
        for txt in ["lemma 19","seed 3","case 3"]:
            self.assertIsNone(activity.decode(dict(item,body=item["body"].replace("lemma 3",txt))))
        with patch.object(quest,"github",side_effect=[USER,item]):
            self.assertEqual(claim.resume(434).ident,434)
        with patch.object(quest,"github",side_effect=[dict(USER,id=333),item]):
            with self.assertRaises(ValueError):
                formal.ProofClaim(key).resume(434)
        self.assertEqual(formal.choose({"MW01"},{(PROJECT,"MW02"):item}),"MW03")

    def test_publication_and_projection(self):
        with tempfile.TemporaryDirectory() as tmp:
            site=Path(tmp)
            path=site/"inbox.json"
            with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"issues"}):
                path.write_text("[[]]")
                self.assertFalse(formal.need_lean(path))
                path.write_text(json.dumps([[row(4)]]))
                self.assertTrue(formal.need_lean(path))
            with patch.object(check,"verify",return_value=dict(status="verified",axioms=[])):
                winners,_=replay([row(4)])
            report=dict(comments_url="",hub=3,ttl=300,snapshot="")
            data=site_builder.publish_formal(site,activity.REPO,report,winners)
            self.assertEqual(len(data["contributions"]),1)
            self.assertNotIn("proof",data["contributions"][0])
            file=site/"formal/proofs/MW01.lean"
            self.assertIn("theorem MW01",file.read_text(encoding="utf8"))
            site_builder.publish_formal(site,activity.REPO,report,{})
            self.assertFalse(file.exists())

    def test_no_submission_when_local_or_rejected(self):
        with tempfile.TemporaryDirectory() as tmp,patch.object(quest,"github") as api:
            file=Path(tmp)/"proof.txt"
            file.write_text("rfl")
            args=SimpleNamespace(file=file,id="MW01",submit=False)
            with patch.object(check,"verify",return_value=dict(status="verified")):
                self.assertTrue(formal.check(args))
            args.submit=True
            with patch.object(check,"verify",return_value=dict(status="rejected")):
                self.assertFalse(formal.check(args))
            api.assert_not_called()

    def test_failure_quota_and_client_rate_limit(self):
        spam=[row(10+i,id=f"MW0{i+1}") for i in range(4)]
        user2=dict(row(20,id="MW04",user=dict(id=99,type="User",login="Bob")))
        with patch.object(check,"verify",side_effect=[
                dict(status="rejected"),dict(status="rejected"),dict(status="timeout"),
                dict(status="verified",axioms=["propext"])]) as call:
            winners,receipts=replay(spam+[user2])
            self.assertEqual(call.call_count,4)
        self.assertEqual([receipts[str(n)]["status"] for n in (10,11,12,13,20)],
                         ["rejected","rejected","timeout","rate_limited","verified"])
        self.assertEqual(winners["MW04"]["owner_id"],99)

        recent=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        old="2020-01-01T00:00:00Z"
        recent_item=dict(row(30),created_at=recent)
        old_item=dict(row(31),created_at=old)
        with patch.object(quest,"github",return_value=[recent_item]):
            with self.assertRaisesRegex(ValueError,"Rate limit"):
                quest.enforce_rate_limit(USER["id"],USER["login"])
        with patch.object(quest,"github",return_value=[old_item]):
            quest.enforce_rate_limit(USER["id"],USER["login"])


if __name__=="__main__":
    unittest.main()

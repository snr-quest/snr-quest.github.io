"""Synthetic SIM controls, all cases, public ledger, claims and opt-in posting."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch
import unittest

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import activity
import audit
import desk
import sim
from test_desk import comment, NOW


def answer(key):
    return audit.solve(sim.spec(key))


def issue(key, number=7, login="Alice"):
    return dict(number=number, state="open", user={"login":login}, **sim.payload(answer(key)))


def args(**overrides):
    defaults = dict(id="A22",answer=None,track=False,submit=False,offline=False,wait=0)
    return SimpleNamespace(**(defaults | overrides))


class SimAuditTests(unittest.TestCase):
    def test_network(self):
        self.assertEqual(len(sim.IDS),180)
        # Compare independent computation paths even away from the fixed phase.
        for n in range(1,37):
            m,k=sim.indices(n)
            self.assertLessEqual((1+m)/8,1)
            self.assertLessEqual((3+k)/8,1)
            for phase in range(180):
                direct=sim.channels(n,phase)
                self.assertEqual(tuple(audit.propagate(m/8,k/8,phase)),direct,(n,phase))
                if not m or not k:
                    self.assertLessEqual(max(map(abs,sim.interaction(direct))),2)
                if m==0:
                    self.assertEqual(sim.decision(direct),[4,0])
                    self.assertEqual(direct,sim.channels(1,phase))
        self.assertEqual(sim.expected("B01"),(0,))
        self.assertEqual(sim.expected("A22"),(7223157,36430113))
        self.assertEqual(sim.expected("B22"),(7284823,))
        self.assertEqual(sim.expected("D22"),(1,81204))
        self.assertEqual(sim.expected("E36"),(124,756958,1))
        self.assertEqual(sim.decision([0,3,0,2,3,0,-3,0]),[13,0])
        self.assertEqual(sum(sim.expected(k)[0]>0 for k in sim.IDS if k[0]=="B"),24)
        self.assertEqual(sum(sim.expected(k)[1]>0 for k in sim.IDS if k[0]=="D"),17)

    def test_certificates(self):
        for i,key in enumerate(sim.IDS,1):
            obj=answer(key)
            self.assertEqual(activity.audit_id(i),key)
            self.assertEqual(sim.verify(obj),key)
            obj["data"][0]+=1
            with self.assertRaises(ValueError):
                sim.verify(obj)
        valid=answer("B01")
        for bad in ([],None,{},dict(valid,id=[]),dict(valid,task="sim-v2"),dict(valid,id="A00"),
                    dict(valid,id="B37"),dict(valid,id="F01"),dict(valid,data=[False]),
                    dict(valid,data=[0.0]),dict(valid,data=[]),dict(valid,source="x")):
            with self.assertRaises(ValueError):
                sim.verify(bad)

    def test_ledger(self):
        first=issue("D01")
        later=issue("D01",8,"Bob")
        dup=first["body"].replace('"id"', '"id":"D01","id"')
        invalids=[dict(first,number=9,body=dup),dict(first,number=10,title=first["title"]+"0"),
                  dict(first,number=11,body=" "*4097),dict(first,number=12,user={"login":"<tag>"}),
                  dict(first,number=13,body="{}"),dict(first,number=14,body="["*1400+"]"*1400),
                  dict(first,number=15,**sim.payload(dict(answer("D01"),data=[1,0])))]
        rows,receipts=sim.ledger([later,first,dict(first,number=16,pull_request={}),*invalids])
        self.assertEqual(rows,{"D01":dict(user="alice",issue=7,data=[4,0])})
        self.assertEqual(receipts["7"]["status"],"verified")
        self.assertEqual(receipts["8"]["status"],"duplicate")
        self.assertNotIn("16",receipts)
        for i in range(9,16):
            self.assertEqual(receipts[str(i)]["status"],"invalid")
        rows,_=sim.ledger([later,dict(first,state="closed")])
        self.assertEqual(rows["D01"]["user"],"bob")
        all_rows=[issue(k,i) for i,k in enumerate(sim.IDS,20)]
        report=desk.summarize({"pilot64-v1":dict(repo=activity.REPO,baseline={"mu_worst":1},entries=[])},
                              audits=sim.ledger(all_rows)[0])
        self.assertEqual(report["ranking"][0]["points"],5)
        self.assertEqual(report["audit"]["entries"],180)
        self.assertEqual(report["total"],180)

    @patch("builtins.print")
    @patch("activity.time.time",return_value=NOW)
    def test_track_and_submit(self,*_):
        events=[]
        def api(endpoint,data=None,paginate=False,method="POST"):
            if paginate:
                return [events[-1:]]
            events.append(comment(body=data["body"]))
            return events[-1]
        lease=activity.AuditReservation(api,sim.TASK,22,1)
        lease.acquire()
        self.assertEqual(activity.decode(events[0])["seed"],"A22")
        with self.assertRaises(ValueError):
            activity.AuditReservation(api,sim.TASK,22,1).acquire()
        lease.progress(1)
        lease.close(True)
        self.assertFalse(activity.active(api))
        self.assertEqual(activity.decode(events[-1])["state"],"finished")
        for scope in ("seed 22","case 22","audit 181","audit 0"):
            self.assertIsNone(activity.decode(comment(body=events[0]["body"].replace("audit 22",scope))))
        with patch("quest.github",return_value={"number":7}) as github,patch("quest.inbox",return_value=[]):
            self.assertTrue(audit.post(answer("A22"),0,None)["posted"])
            github.assert_called_once_with(activity.ISSUES,data=sim.payload(answer("A22")))
        with patch("quest.github") as github,patch("quest.inbox",return_value=[issue("A22")]):
            self.assertFalse(audit.post(answer("A22"),0,None)["posted"])
            self.assertEqual(audit.run(args(submit=True))["status"],"duplicate")
            github.assert_not_called()

    def test_public_build_keeps_valid_audit_separate(self):
        # Drive the same data-only entry point as Pages without any network writes.
        import board
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            inbox=root/"issues.json"
            inbox.write_text(json.dumps([[issue("D22",40),issue("D22",41,"Bob")]]),encoding="ascii")
            with patch.object(board,"ROOT",root),patch.object(board,"accepted",return_value=[]):
                board.build(inbox)
            site=root/"_site"
            receipts=json.loads((site/"receipts.json").read_bytes())
            self.assertEqual(receipts["40"]["status"],"verified")
            self.assertEqual(receipts["41"]["status"],"duplicate")
            self.assertEqual(json.loads((site/"desk.json").read_bytes())["audit"]["entries"],1)
            self.assertEqual(json.loads((site/"audits/sim.json").read_bytes())["results"]["D22"]["data"],[1,81204])
            self.assertEqual(json.loads((site/"board.json").read_bytes())["entries"],[])
            self.assertEqual(len(list((site/"audits/tasks").glob("*.json"))),180)

    def test_flags(self):
        with patch("quest.public") as read,patch("quest.github") as write:
            for case in (args(offline=True,track=True),args(offline=True,submit=True),
                         args(answer=Path("x"),track=True),args(id="X99")):
                with self.assertRaises(ValueError):
                    audit.run(case)
            read.assert_not_called()
            read.return_value=dict(sim.manifest(dict.fromkeys(sim.IDS)),repo=activity.REPO)
            self.assertEqual(audit.run(args(id="auto"))["status"],"no_open_task")
            write.assert_not_called()


if __name__=="__main__":
    unittest.main()

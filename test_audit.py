"""Synthetic SIM controls, all cases, public ledger, claims and opt-in posting."""
import json
from itertools import product
import random
import cmath
import math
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
import hunt
import diffraction as rs
import crosscheck
import sim
from test_desk import comment, NOW


def answer(key):
    return audit.solve(sim.spec(key))


def issue(layer=3,number=7,login="Alice"):
    obj=dict(task=rs.TASK,layer=layer,mask=rs.REFERENCES[layer])
    return dict(number=number,state="open",user=dict(login=login,id=55 if login=="Alice" else 56,type="User"),**rs.payload(obj))


def args(**overrides):
    defaults=dict(layer=3,seed=52,trials=5,answer=None,track=False,submit=False,offline=False,wait=0)
    return SimpleNamespace(**(defaults|overrides))


def mock_start():
    # Lower the test floor only, so no passing real record is shipped as a test fixture.
    refs={n:dict(rs.baseline(n),ppm=1000) for n in rs.LAYERS}
    return patch.object(rs,"baseline",side_effect=refs.__getitem__)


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

    def test_optimum_by_exhaustion(self):
        rng=random.Random(712)
        cases=[[1,1j,-1,-1j],[1,1+1j],[1,0],[3+2j,6+4j,5+2j,-2j]]
        cases+=[[complex(rng.randint(-6,6),rng.randint(-6,6)) for _ in range(n)]
                for n in range(2,7) for _ in range(18)]
        for vals in cases:
            all_masks=["0"+"".join(x) for x in product("0123",repeat=len(vals)-1)]
            powers=[rs.power(vals,m) for m in all_masks]
            best=max(powers)
            target=all_masks[powers.index(best)] if powers.count(best)==1 else None
            self.assertEqual(rs.optimize(vals),target,vals)

    def test_propagation(self):
        for n in rs.LAYERS:
            for y in range(7):
                for x in range(7):
                    z=5/n
                    d=math.hypot(y*.5,x*.5,z)
                    w=.25*(z/d)/d*(1/(2*math.pi*d)-1j)*cmath.exp(2j*math.pi*d)
                    self.assertLess(abs(rs.matrix(n,1)[0][7*y+x]/rs.SCALE-w),8e-11)
            row=rs.baseline(n)
            self.assertGreater(row["powers"][0][0],row["powers"][0][1])
            self.assertTrue(all(a<b for a,b in row["powers"][1:]))
            self.assertTrue(row["stable"])
        # Check integration weights on exact polynomial moments.
        for k in range(24):
            v=sum(w*x**k for x,w in rs.nodes("G12"))
            self.assertAlmostEqual(v,(.25**(k+1)-(-.25)**(k+1))/(k+1),places=14)
        ref=rs.baseline(7)
        self.assertEqual(ref["ppm"],19075)
        self.assertEqual(ref["loss_ppm"],63310)
        self.assertEqual(ref["loss_db"],0.284)
        for n in rs.LAYERS:
            self.assertGreater(rs.baseline(n)["loss_ppm"],0)
        for q in rs.GRIDS[1:]:
            self.assertEqual(rs.optimize(rs.waves(7,q,ref["mask"])),ref["b"])

    def test_ledger(self):
        first=issue()
        later=issue(number=8,login="Bob")
        self.assertEqual(rs.ledger([first])[1]["7"]["status"],"no_improvement")
        with mock_start():
            rows,receipts=rs.ledger([later,first])
            self.assertEqual(receipts["7"]["status"],"verified")
            self.assertEqual(receipts["8"]["status"],"no_improvement")
            self.assertEqual(rows[1]["history"][0]["user"],"alice")
            new,_=rs.ledger([dict(first,state="closed"),later])
            self.assertEqual(new[1]["history"][0]["user"],"bob")
            improved=rs.ledger([issue(n,n) for n in rs.LAYERS])[0]
            report=desk.summarize({"pilot64-v1":dict(repo=activity.REPO,baseline={"mu_worst":1},entries=[])},audits=improved)
            self.assertEqual(report["ranking"],[])
            self.assertEqual(report["audit"]["entries"],9)
        bad=[dict(first,title=first["title"]+"-"),dict(first,user={"login":"<user>"}),
             dict(first,body=" "*4097),dict(first,body='{"mask":"x",'+first["body"][1:]),
             dict(first,body="{}"),dict(first,body="["*1400+"]"*1400)]
        for item in bad:
            self.assertEqual(rs.ledger([item])[1]["7"]["status"],"invalid")
        for obj in [dict(layer=3.0),dict(layer=11),dict(layer=True),dict(mask="0"*50),
                    dict(mask="1"*49),dict(mask="0"*48+"4"),dict(score=300000),dict(task="sim-v1")]:
            with self.assertRaises(ValueError):
                rs.verify(json.loads(first["body"])|obj)
        self.assertEqual(rs.ledger([dict(first,pull_request={})])[1],{})

    def test_independent_integration(self):
        check=crosscheck.compare(rs.baseline(7),128)
        self.assertTrue(check["agrees"])
        self.assertLess(check["max_deviation_from_G12"],1e-8)
        self.assertAlmostEqual(check["gap"],.019448418,places=8)

    @patch("builtins.print")
    @patch("activity.time.time",return_value=NOW)
    def test_track_and_submit(self,*_):
        events=[]
        def api(endpoint,data=None,paginate=False,method="POST"):
            if paginate:
                return [events[-1:]]
            events.append(comment(body=data["body"]))
            return events[-1]
        lease=activity.AuditReservation(api,rs.TASK,7,1)
        lease.acquire()
        self.assertEqual(activity.decode(events[0])["seed"],"L7")
        with self.assertRaises(ValueError):
            activity.AuditReservation(api,rs.TASK,7,1).acquire()
        lease.progress(1)
        lease.close(True)
        self.assertFalse(activity.active(api))
        for scope in ("seed 7","case 7","audit 11","audit 1"):
            self.assertIsNone(activity.decode(comment(body=events[0]["body"].replace("audit 7",scope))))
        obj=json.loads(issue()["body"])
        with patch("quest.github",return_value={"number":7}) as github,patch("quest.inbox",return_value=[]):
            with patch("crosscheck.compare",return_value={"agrees":False}):
                self.assertEqual(hunt.post(obj,0,None)["status"],"integration_disagreement")
            self.assertFalse(hunt.post(obj,0,None)["posted"])
            github.assert_not_called()
            with mock_start():
                self.assertTrue(hunt.post(obj,0,None)["posted"])
                github.assert_called_once_with(activity.ISSUES,data=rs.payload(obj))

    def test_build_and_receipts(self):
        import board
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            inbox=root/"issues.json"
            inbox.write_text(json.dumps([[issue(7,40),issue(7,41,"Bob")]]),encoding="ascii")
            with patch.object(board,"ROOT",root),patch.object(board,"accepted",return_value=[]),mock_start():
                board.build(inbox)
            site=root/"_site"
            receipts=json.loads((site/"receipts.json").read_bytes())
            self.assertEqual(receipts["40"]["status"],"verified")
            self.assertEqual(receipts["41"]["status"],"no_improvement")
            self.assertEqual(json.loads((site/"desk.json").read_bytes())["audit"]["entries"],1)
            self.assertEqual(json.loads((site/"audits/rs.json").read_bytes())["tracks"][5]["best"],19075)
            self.assertEqual(json.loads((site/"board.json").read_bytes())["entries"],[])
            self.assertEqual(len(list((site/"audits/tasks").glob("*.json"))),180)
            self.assertIn("C-MA-002-Cell-Area-Approximation",(site/"audits/index.html").read_text(encoding="utf8"))
            self.assertNotIn("--submit",(site/"audits/practice.txt").read_text(encoding="utf8"))

    def test_flags_and_search(self):
        with patch("quest.public") as read,patch("quest.github") as write:
            for case in (args(offline=True,track=True),args(offline=True,submit=True),
                         args(answer=Path("x"),track=True),args(layer=11,offline=True)):
                with self.assertRaises(ValueError):
                    hunt.run(case)
            read.assert_not_called()
            with tempfile.TemporaryDirectory() as temp,patch.object(hunt,"ROOT",Path(temp)):
                run=hunt.run(args(offline=True))
                self.assertFalse(run["posted"])
                replay=hunt.run(args(offline=True,answer=Path(run["witness"])))
                self.assertEqual(run["result"],replay["result"])
            write.assert_not_called()
        all_claims=[(rs.TASK,"L"+str(n)) for n in rs.LAYERS]
        self.assertEqual(hunt.select(rs.ledger()[0],all_claims[:-1],42),10)
        with self.assertRaises(ValueError):
            hunt.select(rs.ledger()[0],all_claims,42)


if __name__=="__main__":
    unittest.main()

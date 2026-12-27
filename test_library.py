"""Public input, withdrawal, evidence replay and point boundary tests."""
from pathlib import Path
import json
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import desk
import identity
import library as lib
import formal
import roadmap


def issue(n,uid,data):
    return dict(data,state="open",user=dict(login="test"+str(uid),type="User",id=uid),number=n)


def scores(winners,certs):
    boards={"pilot64-v1":dict(repo="",baseline={"mu_worst":1},entries=[])}
    return {r["owner_id"]:r["points"] for r in desk.summarize(
        boards,certs=certs,transfers=winners)["ranking"]}


class LibraryTests(unittest.TestCase):
    def test_scope(self):
        for x in [lib.energy.control("E99Q"),lib.energy.control("E90R"),lib.sensing.control("B04")]:
            with self.assertRaises(ValueError):
                lib.certificate(x)
        for x in [lib.sensing.DEMO,lib.energy.control("E99R")]:
            c=lib.certificate(x)
            self.assertFalse(c["eligible"])
            self.assertNotEqual(c["sha256"],lib.certificate(x,1,2)["sha256"])
            self.assertLess(c["floor_ppm"]*c["target"][1],10**6*c["target"][0])
        for bad in ["sorry","rfl\n#eval 1","exact ES01"]:
            with self.assertRaises(ValueError):
                lib.payload("LR01",1,"a"*64,bad)

    def test_numeric_replay(self):
        lab=lib.sensing
        x=lab.search("B09",128,7)
        self.assertTrue(x)
        rows,rec=lab.ledger([issue(4,55,lab.payload(x))])
        self.assertEqual(rec["4"]["status"],"verified")
        c=lib.sources(rows,[])[4]
        self.assertEqual(c["half"],lab.challenge(x)["lower"])
        self.assertNotEqual(c["sha256"],lib.certificate(x,4,23)["sha256"])
        with self.assertRaises(ValueError):
            lib.sources([dict(rows[0],lower=c["half"]+1)],[])

    def test_digest_order_and_attribution(self):
        # Abstract input fixture, not a public candidate. Mock the Lean subprocess only.
        c=dict(lib.certificate(lib.energy.control("E99R"),4,20),user="num",eligible=True)
        post=lib.payload("LR01",4,c["sha256"],"rfl")
        rows=[issue(5,21,post),issue(6,22,post)]
        with patch.object(lib,"check",return_value=dict(status="verified",axioms=[])) as run:
            wins,rec=lib.ledger(identity.Registry(rows[::-1]).submissions,{4:c},True)
            self.assertEqual(run.call_count,1)
            self.assertEqual(rec["6"]["status"],"duplicate")
            self.assertEqual(wins["LR01"]["issue"],5)
            self.assertEqual(scores(wins,{4:c}),{})
            task=dict(code="L-FL-003-Error-Sensing-Obstruction",path=next(iter(roadmap.PATHS)),page="",title="",background="")
            atlas=roadmap.home_map({"es-v1":task},rec)
            self.assertEqual(atlas[0]["projects"][0]["recent"],[5])
            self.assertEqual(scores(lib.ledger([issue(5,20,post)],{4:c},True)[0],{4:c}),{})
            wins,_=lib.ledger(identity.Registry([dict(rows[0],state="closed"),rows[1]]).submissions,{4:c},True)
            self.assertEqual(wins["LR01"]["issue"],6)
            self.assertEqual(scores(wins,{4:c}),{})
        invalid=[issue(8,21,dict(post,body=post["body"][:-1]+',"points":20}')),
                 issue(9,21,dict(post,title=post["title"]+"!")),
                 issue(10,21,dict(post,title="SNR Agent #3 | "+post["title"]))]
        self.assertFalse(lib.ledger(identity.Registry(invalid).submissions,{4:c},True)[0])
        with patch.object(lib,"check") as run:
            for first,sources,status in [(rows[0],{},"stale"),(rows[0],{4:dict(c,sha256="0"*64)},"stale"),
                    (issue(3,21,post),{4:c},"stale"),(rows[0],{4:dict(c,eligible=False)},"insufficient"),
                    (issue(7,21,post),{4:dict(c,goal="unknown")},"stale")]:
                wins,rec=lib.ledger([first],sources,True)
                self.assertEqual(rec[str(first["number"])]["status"],status)
                self.assertEqual(scores(wins,sources),{})
            run.assert_not_called()
        self.assertEqual(lib.ledger(rows,{4:c},False)[1]["5"]["status"],"pending")
        with patch.object(lib,"check",return_value=dict(status="rejected")):
            self.assertFalse(lib.ledger(rows,{4:c},True)[0])

    def test_signal_order_and_library_only(self):
        for lab,case,a,b in [
                (lib.sensing,"B09",[31,12,27,1],[31,1,123,1]),
                (lib.energy,"E99R",[18000,390,3000],[29000,390,1375])]:
            x,y=[dict(lab.control(case),shape=s) for s in (a,b)]
            one,two=lab.payload(x),lab.payload(y)
            original=[issue(1,10,one),issue(2,11,two),issue(3,12,two)]
            rows,rec=lab.ledger(original[::-1])
            self.assertEqual([r["issue"] for r in rows],[1,2])
            self.assertEqual(rec["2"]["status"],"verified")
            self.assertFalse(rec["2"]["record"])
            self.assertTrue(rec["2"]["library_eligible"])
            self.assertEqual(rec["3"]["status"],"not_improved")
            self.assertEqual([r["issue"] for r in lab.manifest(rows)["records"]],[1])
            certs=lib.sources(rows,[])
            self.assertFalse(certs[1]["eligible"])
            self.assertTrue(certs[2]["eligible"])
            self.assertEqual(certs[2]["owner_id"],11)
            # Removing the stronger record changes the board, never the proof pin.
            surviving=lib.sources(lab.ledger(original[1:])[0],[])
            self.assertTrue(surviving[2]["record"])
            self.assertEqual(certs[2]["sha256"],surviving[2]["sha256"])
            swapped=lib.sources(lab.ledger([issue(1,11,two),issue(2,10,one)])[0],[])
            self.assertEqual([c["candidate"] for c in swapped.values() if c["eligible"]],[y])
            # A valid score alone cannot authorize the non-record path.
            with patch.object(lab,"stress",side_effect=[{},ValueError("independent replay failed")]):
                rows,rec=lab.ledger(original[:2])
                self.assertEqual(rec["2"]["status"],"invalid")
                self.assertNotIn(2,lib.sources(rows,[]))

    def test_library_search(self):
        for case in lib.LANES:
            x=lib.search(case,512,7)
            c=lib.certificate(x,2,1)
            self.assertTrue(c["eligible"])
            self.assertNotEqual(lib.search(case,512,7,[c]),x)

    def test_single_symbolic_goal(self):
        self.assertEqual(list(lib.GOALS),["LR01"])
        self.assertEqual(lib.GOALS["LR01"]["points"],0)
        self.assertTrue(lib.GOALS["LR01"]["practice"])
        certs={}
        for n,lab,case,shape in [(1,lib.sensing,"B09",[31,1,123,1]),
                                (2,lib.energy,"E99R",[29000,390,1375])]:
            x=dict(lab.control(case),shape=shape)
            certs[n]=dict(lib.certificate(x,n,n),user="upstream")
            self.assertTrue(certs[n]["eligible"])
        scripts=[lib.lean(c,"skip") for c in certs.values()]
        self.assertEqual(*(s.split("theorem application")[0] for s in scripts))
        self.assertNotEqual(*scripts)
        with self.assertRaises(ValueError):
            lib.payload("LR02",2,certs[2]["sha256"],"rfl")
        posts=[issue(n+2,n+2,lib.payload("LR01",n,c["sha256"],"rfl")) for n,c in certs.items()]
        with patch.object(lib,"check",return_value=dict(status="verified",axioms=[])):
            wins,rec=lib.ledger(posts,certs,True)
            self.assertEqual(rec["4"]["status"],"duplicate")
            self.assertEqual(wins["LR01"]["issue"],3)
            self.assertEqual(scores(wins,certs),{})
            wins,rec=lib.ledger(posts,{2:certs[2]},True)
            self.assertEqual(rec["3"]["status"],"stale")
            self.assertEqual(wins["LR01"]["issue"],4)
            self.assertEqual(scores(wins,{2:certs[2]}),{})

    def test_practice_scoring(self):
        from proof_projects import PRACTICE,TASKS
        self.assertEqual(len(PRACTICE),15)
        self.assertEqual({k for k in TASKS if desk.original_points(k)==0},PRACTICE)
        self.assertNotIn(formal.choose(set(),{},"es-v1"),PRACTICE)
        def proof(n,uses):
            return dict(issue=n,task="es-v1",user=str(n),owner_id=n,status="verified",uses=uses)
        records={"ES11":proof(1,[]),"ES12":proof(2,["ES11"])}
        boards={"pilot64-v1":dict(repo="",baseline={"mu_worst":1},entries=[])}
        ranking=desk.summarize(boards,proofs=records)["ranking"]
        self.assertEqual(len(ranking),1)
        self.assertEqual(ranking[0]["points"],desk.original_points("ES11"))
        records["ES27"]=proof(3,["ES12"])
        ranking=desk.summarize(boards,proofs=records)["ranking"]
        practice=next(r for r in ranking if r["owner_id"]==2)
        self.assertEqual(practice["breakdown"],dict(original=0,reuse=10,warmup=0))

    def test_agent_and_lean_plan(self):
        post=lib.payload("LR01",2,"1"*64,"rfl")
        tag=issue(4,11,dict(post,title="SNR Agent #3 | "+post["title"]))
        agent=issue(3,11,identity.payload("agent",dict(name="test",model="local")))
        self.assertEqual(identity.Registry([tag,agent]).submissions[0]["agent"],3)
        with patch.dict("os.environ",GITHUB_EVENT_NAME="issues"):
            from tempfile import TemporaryDirectory
            with TemporaryDirectory() as tmp:
                f=Path(tmp)/"items.json"
                f.write_text(json.dumps([[tag,agent]]))
                self.assertTrue(formal.need_lean(f))


def check_site():
    root=Path("_site/library")
    data=json.loads((root/"index.json").read_bytes())
    report=json.loads(Path("_site/desk.json").read_bytes())
    assert report["library"]["transfers"]==len(data["results"])
    assert data["goals"]==lib.GOALS and data["lanes"]==lib.LANES
    from proof_projects import PROJECTS,PRACTICE
    tasks=[t for module in PROJECTS.values()
           for t in json.loads((root.parent/"formal"/module.MANIFEST).read_bytes())["tasks"]]
    assert {t["id"] for t in tasks if t["practice"]}==PRACTICE
    assert all(t["original_points"]==desk.original_points(t["id"]) for t in tasks)
    for row in [*data["references"],*data["certificates"]]:
        assert json.loads((root/(row["sha256"]+".json")).read_bytes())==row
        rebuilt=lib.certificate(row["candidate"],row["issue"],row["owner_id"])
        assert all(row[k]==v for k,v in rebuilt.items())
    for ref in data["references"]:
        name="Example"+ref["candidate"]["case"]
        text=(root/(name+".lean")).read_text(encoding="utf8")
        assert text==lib.demo(ref)
        result=lib.mw_check.run_lean(text,[name])
        assert result["status"]=="verified",result
    print("Library manifest, certificate replay and both integer Lean examples verified.")


if __name__=="__main__":
    if "--site" in sys.argv:
        check_site()
    else:
        unittest.main()

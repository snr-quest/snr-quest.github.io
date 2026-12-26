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
        post=lib.payload("LR02",4,c["sha256"],"rfl")
        rows=[issue(5,21,post),issue(6,22,post)]
        with patch.object(lib,"check",return_value=dict(status="verified",axioms=[])) as run:
            wins,rec=lib.ledger(identity.Registry(rows[::-1]).submissions,{4:c},True)
            self.assertEqual(run.call_count,1)
            self.assertEqual(rec["6"]["status"],"duplicate")
            self.assertEqual(scores(wins,{4:c}),{20:10,21:20})
            task=dict(code="FL-003",path=next(iter(roadmap.PATHS)),page="",title="",background="")
            atlas=roadmap.home_map({"es-v1":task},rec)
            self.assertEqual(atlas[0]["projects"][0]["recent"],[5])
            self.assertEqual(scores(lib.ledger([issue(5,20,post)],{4:c},True)[0],{4:c}),{20:20})
            wins,_=lib.ledger(identity.Registry([dict(rows[0],state="closed"),rows[1]]).submissions,{4:c},True)
            self.assertEqual(scores(wins,{4:c}),{20:10,22:20})
        invalid=[issue(8,21,dict(post,body=post["body"][:-1]+',"points":20}')),
                 issue(9,21,dict(post,title=post["title"]+"!")),
                 issue(10,21,dict(post,title="SNR Agent #3 | "+post["title"]))]
        self.assertFalse(lib.ledger(identity.Registry(invalid).submissions,{4:c},True)[0])
        with patch.object(lib,"check") as run:
            for first,sources,status in [(rows[0],{},"stale"),(rows[0],{4:dict(c,sha256="0"*64)},"stale"),
                    (issue(3,21,post),{4:c},"stale"),(rows[0],{4:dict(c,eligible=False)},"insufficient"),
                    (issue(7,21,lib.payload("LR01",4,c["sha256"],"rfl")),{4:c},"stale")]:
                wins,rec=lib.ledger([first],sources,True)
                self.assertEqual(rec[str(first["number"])]["status"],status)
                self.assertEqual(scores(wins,sources),{})
            run.assert_not_called()
        self.assertEqual(lib.ledger(rows,{4:c},False)[1]["5"]["status"],"pending")
        with patch.object(lib,"check",return_value=dict(status="rejected")):
            self.assertFalse(lib.ledger(rows,{4:c},True)[0])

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
    assert data["goals"]==lib.GOALS
    for row in [*data["references"],*data["certificates"]]:
        assert json.loads((root/(row["sha256"]+".json")).read_bytes())==row
        rebuilt=lib.certificate(row["candidate"],row["issue"],row["owner_id"])
        assert all(row[k]==v for k,v in rebuilt.items())
    for ref in data["references"]:
        name="Example"+ref["goal"]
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

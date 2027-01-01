"""Research Tree constraints and synthetic GitHub review replay. No external writes."""
import json
import os
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import desk
import identity
from identity import Registry
from test_identity import ADMIN, approve, request
from test_workshop import SPEC, event, roles, thread, statuses
import library
import research_tree as rt
from tree_spec import NODES, SPLITS, ROOTS
import tree_proofs as tp
import workshop as ws

ROOT = "tree:CD-004"
LEAF = "tree:CD-005-B"
ANSWERS = dict(coverage="All directions at the same tolerance", hardest="No bound on the other side",
               children=["Construct only", "Necessary condition only"])
CHILDREN = [dict(claim="One controlled side", reduction="Fix the endpoint"),
            dict(claim="A second obstacle", reduction="Only the complementary bound")]


def plan(key=ROOT, children=None):
    return dict(basis=rt.project(key)["basis"],children=[] if children is None else children)


def proposal(n=14, uid=13, key=ROOT, origin=0, children=None):
    return event(n,uid,"draft",**SPEC,target=key,suggestion=origin,plan=plan(key,children))


def version(rows):
    r=thread(rows)
    return dict(issue=r["issue"],digest=r["versions"][-1]["digest"])


def decision(rows,n,uid,answers=ANSWERS):
    return event(n,uid,"review",**version(rows),decision="approve",reason="Compared the branches",
                 **(dict(assessment=answers) if answers is not None else {}))


def archive(rows,n,uid):
    return event(n,uid,"publish",**version(rows),approval=thread(rows)["approval"])


def manifests(rows=(),proofs=None,tree_wins=None):
    book=library.manifest({}, {}, proofs or {}, "test/repo", "preview")
    data,links=rt.manifest(book,Registry(rows).workshop.export(),tree_wins)
    return data,book,links


class Structure(unittest.TestCase):
    def test_proposals_are_open_and_prerequisites_are_external(self):
        data,book,index=manifests()
        self.assertEqual(len(data["nodes"]),105)
        self.assertEqual(len(data["proof_targets"]),140)
        self.assertEqual(len(data["prerequisites"]),16)
        self.assertEqual(len(SPLITS),34)
        self.assertFalse(set(data["prerequisites"]) & set(data["nodes"]))
        self.assertFalse(any(c["verified"] for c in index["roots"]))
        self.assertEqual([c["total_targets"] for c in index["roots"]],[10,28,30,32,40])
        self.assertEqual([c["solved_targets"] for c in index["roots"]],[0,0,0,0,0])
        self.assertEqual(data["roots"]["CD-005"]["joint"],"RT5.Joint")
        self.assertEqual(data["roots"]["CD-005"]["joint_target"]["id"],"CD-005-JOINT")
        self.assertEqual(data["roots"]["CD-005"]["joint_target"]["points"],400)
        self.assertFalse(data["compiler_uses"])
        practice = {"CD-008-A2", "CD-005-XL-JOIN", "CD-005-XH-JOIN",
                    *("CD-010-"+s for s in "A1 A11 A12 A21 A22 B1 B11 B12 B2 B4 C14 D3".split()),
                    *(f"CD-010{s}-JOIN" for s in ("","-A","-A1","-A2","-B","-B1","-C","-C1","-D")),
                    *("CD-009-"+s for s in "A A1 A2 A3 B1 B11 B12 B22 C13".split()),
                    *(f"CD-009{s}-JOIN" for s in ("","-A","-B","-B1","-B2","-C","-C1","-C2")),
                    *(f"CD-008{s}-JOIN" for s in ("", "-A", "-B", "-C", "-C3", "-D"))}
        for n in data["nodes"].values():
            self.assertEqual(n["status"],"open")
            self.assertTrue(n["submissions"])
            self.assertEqual(n["points"]>0,n["id"] not in practice)
            self.assertEqual(n["level"],len(n["path"]))
            self.assertEqual(n["review"]["status"],"proposed" if n["children"] else "unsplit")
            self.assertIn(n["target"],rt.brief(data,n["id"],"https://example.org/"))
            self.assertIn(n["starter"],rt.brief(data,n["id"],"https://example.org/"))
            if n["split"]:
                self.assertEqual(n["split"]["join_id"],tp.join_id(n["id"]))
                self.assertEqual(n["split"]["join_points"]>0,n["split"]["join_id"] not in practice)

    def test_air_scope_and_isolation(self):
        data,_,index=manifests()
        case=data["roots"]["CD-010"]
        self.assertEqual(case["proof_sources"],["formal/AirCalibrationTree.lean","formal/AirCalibration.lean"])
        nodes=[n for n in data["nodes"].values() if n["root"]=="CD-010"]
        self.assertEqual((len(nodes),sum(not n["children"] for n in nodes),max(n["level"] for n in nodes)),(31,22,4))
        self.assertFalse(any(n["prerequisites"] for n in nodes))
        self.assertFalse(any(e["target"].startswith("CD-010") for e in index["links"]))
        self.assertEqual(data["nodes"]["CD-010-A11"]["path"],["CD-010","CD-010-A","CD-010-A1","CD-010-A11"])
        self.assertEqual(data["nodes"]["CD-010-C11"]["votes"],2)
        for suffix,goal in [("","LCD010_AirCalibration.Conjecture"),("-B2","RT10.ZeroSlice"),
                            ("-C11","RT10.DelayRank"),("-D4","RT10.AtLower"),("-JOIN","RT10.RootJoin")]:
            self.assertEqual(data["proof_targets"]["CD-010"+suffix]["goal"],goal)
        for tid,row in data["proof_targets"].items():
            air=row["root"]=="CD-010"
            self.assertEqual("formal/AirCalibration.lean" in tp.target_sources(tid),air)
            self.assertEqual("AirCalibrationTree.lean" in rt.brief(data,tid,"https://example.org/"),air)
            if air:
                self.assertEqual(list(tp.target_sources(tid)),case["proof_sources"])
                self.assertFalse(row["existential"])
                self.assertIn("import AirCalibrationTree\n",tp.starter(tid))
                self.assertIn("open LCD010_AirCalibration RT10",tp.starter(tid))
        root=rt.source_text("formal/AirCalibration.lean")
        self.assertNotRegex(root,r"\b(?:RT10|Geometry|Expansion|Approximation|Hardware|Stack)\b")
        for text in ("3 ≤ a ∧ a ^ 2 ≤ K", "hi - lo < (K : ℝ) / B", "phase (tone B k) (d / B)",
                     "(Fin c → Square a) × (Fin c → Fin K → ℂ)", "energy (weight w k * G k - 1)",
                     "sInf (Set.range", "a * (a + 1) / 2", "η ^ 2 * (η ^ 2 + d ^ 2)",
                     "τ + t / B < hi", "0 < η → η < r → 0 ≤ d → d < t",
                     "∀ᵐ s ∂(volume : Measure (Scene a)), Admissible lo hi s →",
                     "(threshold a - 1)) belowScale", "(threshold a)) atScale"):
            self.assertIn(text,root)
        preview="\n".join(data["nodes"]["CD-010-A11"]["declarations"])
        for text in ("abbrev Design ", "abbrev Stack ", "def weight ", "def stack "):
            self.assertIn(text,preview)
        self.assertNotIn("def Geometry",preview)

    def test_isac_scope_and_isolation(self):
        data,_,index=manifests()
        case=data["roots"]["CD-009"]
        self.assertEqual(case["proof_sources"],["formal/ISACTree.lean","formal/ISAC.lean"])
        nodes=[n for n in data["nodes"].values() if n["root"]=="CD-009"]
        self.assertEqual((len(nodes),sum(not n["children"] for n in nodes),max(n["level"] for n in nodes)),(24,16,4))
        self.assertFalse(any(n["prerequisites"] for n in nodes))
        self.assertFalse(any(e["target"].startswith("CD-009") for e in index["links"]))
        self.assertEqual(data["nodes"]["CD-009-B22"]["path"],["CD-009","CD-009-B","CD-009-B2","CD-009-B22"])
        self.assertEqual(data["nodes"]["CD-009-C13"]["votes"],2)
        self.assertEqual(data["proof_targets"]["CD-009"]["goal"],"LCD009_ISACReferenceBits.Conjecture")
        self.assertEqual(data["proof_targets"]["CD-009-C2-JOIN"]["goal"],"RT9.LowBudgetJoin")
        self.assertEqual(data["proof_targets"]["CD-009-C23"]["goal"],"RT9.GaussianRatio")
        for tid,row in data["proof_targets"].items():
            isac=row["root"]=="CD-009"
            self.assertEqual("formal/ISAC.lean" in tp.target_sources(tid),isac)
            self.assertEqual("ISACTree.lean" in rt.brief(data,tid,"https://example.org/"),isac)
            if isac:
                self.assertEqual(list(tp.target_sources(tid)),case["proof_sources"])
                self.assertFalse(row["existential"])
                self.assertIn("import ISACTree\n",tp.starter(tid))
                self.assertIn("open LCD009_ISACReferenceBits RT9",tp.starter(tid))
                self.assertNotIn("MiLACTree",tp.starter(tid))
        root=rt.source_text("formal/ISAC.lean")
        self.assertNotRegex(root,r"\b(?:Bank|Selects|Searches|envelope|profile|RT9)\b")
        for text in ("gaussianReal 0 (1 / 2 : ℝ≥0)", "Set.Ico (0 : ℝ) 1",
                     "x (t - d.1)", "Fin (2 ^ b)", "encode : Wave n → Message b",
                     "decode : Message b × Wave n → Grid n", "enc_meas : Measurable encode",
                     "dec_meas : Measurable decode", "1 - ε ≤ success γ s",
                     "k < b → ¬ Feasible n γ ε k", "∀ᶠ n : ℕ in atTop, 2 ≤ n",
                     "∃ b : ℕ, Minimum n γ ε b", "|(b : ℝ) - center γ q n| ≤ δ * Real.sqrt (gridBits n)"):
            self.assertIn(text,root)
        preview="\n".join(data["nodes"]["CD-009-B12"]["declarations"])
        for text in ("abbrev Bank ","abbrev Wave ","abbrev Message ","def shift ","def score "):
            self.assertIn(text,preview)
        self.assertNotIn("def TruePeak",preview)

    def test_milac_partition_and_source_isolation(self):
        data,_,index=manifests()
        case=data["roots"]["CD-008"]
        self.assertEqual(case["proof_sources"],["formal/MiLACTree.lean","formal/MiLAC.lean"])
        self.assertEqual(case["tree_source"],"formal/MiLACTree.lean")
        nodes=[n for n in data["nodes"].values() if n["root"]=="CD-008"]
        self.assertEqual((len(nodes),sum(not n["children"] for n in nodes),max(n["level"] for n in nodes)),(23,16,4))
        self.assertTrue(all(not n["prerequisites"] for n in nodes))
        self.assertFalse(any(e["target"].startswith("CD-008") for e in index["links"]))
        for tid,p in data["proof_targets"].items():
            text=rt.brief(data,tid,"https://example.org/")
            self.assertEqual(p["practice"],p["points"]==0)
            self.assertEqual("MiLACTree.lean" in text,p["root"]=="CD-008")
            if p["root"]=="CD-008":
                self.assertFalse(p["existential"])
                self.assertNotIn("ResearchTree.lean",text)
                self.assertIn("import MiLACTree\n",tp.starter(tid))
                self.assertNotIn("import ResearchTree",tp.starter(tid))
                self.assertIn("Practice · no points" if p["practice"] else "Original",tp.starter(tid))
        self.assertEqual(data["proof_targets"]["CD-008"]["goal"],"LCD008_MiLACRigidity.Conjecture")
        self.assertEqual(data["proof_targets"]["CD-008-D32"]["goal"],"RT8.ReflectionKernel")
        self.assertEqual(data["proof_targets"]["CD-008-C3-JOIN"]["goal"],"RT8.SynthesisJoin")
        self.assertEqual(data["nodes"]["CD-008-C31"]["path"],["CD-008","CD-008-C","CD-008-C3","CD-008-C31"])
        self.assertEqual(data["nodes"]["CD-008-C31"]["votes"],2)
        self.assertTrue(all(n["review"]["approvals"]==0 for n in nodes))

    def test_target_briefs_and_root_status_follow_only_their_own_receipt(self):
        import site_builder as builder
        def receipt(i):
            return dict(issue=i,user="fixture",owner_id=31,digest="0"*20,axioms=[])
        wins={k:receipt(i) for i,k in enumerate(("CD-005-JOIN","CD-005-S-JOIN","CD-005-X-JOIN"),1)}
        data,_,book=manifests(tree_wins=wins)
        summary=builder.tree_summary(data,"CD-005")
        self.assertEqual((summary["verified_targets"],summary["total_targets"]),(3,28))
        self.assertIsNone(summary["proof"])
        self.assertIn("CD-005",summary["open_targets"])
        self.assertIn("CD-005-JOINT",summary["open_targets"])
        self.assertIn("3/7 verified",builder.target_progress(data,"CD-005"))
        for p in book["proofs"]:
            self.assertEqual(p["page"],rt.target_page(p["id"]))
            self.assertIn("&target="+p["id"],p["page"])
            txt=rt.brief(data,p["id"],"https://example.org/")
            self.assertIn("Do not resubmit",txt)
            self.assertNotIn("--submit",txt)
            self.assertIn(p["proof"],txt)
        self.assertNotIn("remains to be justified",rt.brief(data,"CD-005","https://example.org/"))
        self.assertIn("CD-005-JOINT proof.txt",rt.brief(data,"CD-005-JOINT","https://example.org/"))
        wins["CD-005-JOINT"]=receipt(4)
        data,_,_=manifests(tree_wins=wins)
        self.assertIsNone(builder.tree_summary(data,"CD-005")["proof"])
        self.assertNotIn("remains open",rt.brief(data,"CD-005-S","https://example.org/"))
        self.assertNotIn("witness is missing",rt.brief(data,"CD-005","https://example.org/"))
        wins["CD-005"]=receipt(5)
        data,_,_=manifests(tree_wins=wins)
        self.assertEqual(builder.tree_summary(data,"CD-005")["proof"]["issue"],5)
        self.assertFalse(data["nodes"]["CD-005"]["submissions"])
        self.assertNotIn("--submit",rt.brief(data,"CD-005","https://example.org/"))

    def test_duplicate_parent_or_child_rejected(self):
        for spare in (SPLITS[0],dict(SPLITS[0],parent="CD-004-L0"),
                      dict(SPLITS[0],parent="CD-004-L0",children=["ED01","ED02"])):
            with self.assertRaises(ValueError):
                rt.validate(NODES,[*SPLITS,spare])
        for children in ([], ["CD-004-U"], ["CD-004-U"]*2, ["CD-004-U"]*5,
                         ["CD-004","CD-004-U"], ["CD-004-U","CD-005-X"]):
            with self.assertRaises(ValueError):
                rt.validate(NODES,[dict(SPLITS[0],children=children),*SPLITS[1:]])

    def test_unknown_or_relabelled_statements_rejected(self):
        for bad in (dict(target=NODES[1]["target"]),dict(prerequisites=["FAKE"]),
                    dict(claim=["  "+NODES[1]["claim"][0]+"。","New label"]),dict(risk=["",""])):
            with self.assertRaises(ValueError):
                rt.validate([dict(NODES[0],**bad),*NODES[1:]],SPLITS)
        with self.assertRaises(ValueError):
            rt.validate(NODES,SPLITS[1:])
        with self.assertRaises(ValueError):
            rt.validate(NODES,[dict(SPLITS[0],assembly=None),*SPLITS[1:]])

    def test_depth_cycle_and_disconnected_subtrees(self):
        def n(key):
            return dict(NODES[0],id="CD-004-"+key,target="T"+key,claim=["题"+key,"Item"+key])
        def s(key,c,d):
            return dict(SPLITS[0],parent="CD-004-"+key,join="J"+key,
                        children=["CD-004-"+c,"CD-004-"+d])
        chain=[*SPLITS,s("U0","A","B"),s("B","C","D")]
        nodes=[*NODES,*map(n,"ABCD")]
        self.assertEqual(rt.validate(nodes,chain)["CD-004-D"]["level"],5)
        with self.assertRaisesRegex(ValueError,"five"):
            rt.validate([*nodes,n("E"),n("F")],[*chain,s("D","E","F")])
        with self.assertRaisesRegex(ValueError,"cycle"):
            rt.validate(nodes,[*SPLITS,s("A","B","C"),s("B","A","D")])

    def test_compiler_edges_and_recommendations_are_disjoint(self):
        def proof(key,uses):
            return dict(task="cd-v1",status="verified",issue=int(key[2:]),user="author",uses=uses)
        rows={k:proof(k,["ED02"] if k=="ED03" else []) for k in ["ED01","ED02","ED03","ED04"]}
        rows["ED16"]=dict(proof("ED16",[]),status="invalid")
        data,book,index=manifests(proofs=rows)
        self.assertEqual([c["verified"] for c in index["roots"]],[4,0,0,0,0])
        self.assertEqual(data["compiler_uses"],[dict(kind="lean",source="ED02",target="ED03")])
        self.assertTrue(all(e["kind"]=="prerequisite" for e in index["links"]))
        self.assertTrue(all(e["kind"]!="prerequisite" for e in book["edges"]))
        self.assertEqual(data["prerequisites"]["ED02"]["evidence"]["used_by"],["ED03"])
        self.assertIsNone(data["prerequisites"]["ED16"]["evidence"])
        self.assertFalse(data["prerequisites"]["ED04"]["evidence"]["uses"])
        self.assertEqual(data["prerequisites"]["ED01"]["evidence"]["project"],"FL-005")
        self.assertTrue(data["prerequisites"]["ED01"]["evidence"]["practice"])
        self.assertGreater(len(data["prerequisites"]["ED04"]["nodes"]),1)
        with self.assertRaises(ValueError):
            manifests(proofs={"ED03":rows["ED03"]})


class Reviews(unittest.TestCase):
    def test_new_draft_is_maintainer_only_and_nonrepeatable(self):
        rows=roles()+[event(11,25,"suggest",target=ROOT,text="Look at endpoints"),
                     proposal(12,11),proposal(13,25),proposal(origin=11),proposal(15)]
        self.assertEqual(statuses(rows,11,12,13,14,15),
                         ["suggested","forbidden","forbidden","awaiting_review","duplicate"])
        self.assertEqual(len(Registry(rows).workshop.threads),1)
        self.assertEqual(manifests(rows)[0]["nodes"]["CD-004"]["review"]["suggestions"],1)
        self.assertEqual(statuses(roles()+[proposal(12,ADMIN)],12),["awaiting_review"])
        admin_rows=roles()+[proposal(12,ADMIN)]
        self.assertEqual(statuses(admin_rows+[decision(admin_rows,13,ADMIN)],13),["conflict"])
        admin_reviewed=admin_rows+[decision(admin_rows,13,11)]
        self.assertEqual(statuses(admin_reviewed+[archive(admin_reviewed,14,ADMIN)],14),["conflict"])
        self.assertEqual(statuses(rows+[decision(rows,16,13)],16),["conflict"])
        self.assertEqual(statuses(rows+[event(16,12,"revise",**version(rows),**SPEC,plan=plan())],16),["forbidden"])
        self.assertEqual(statuses(roles()+[event(14,13,"draft",target=ROOT,suggestion=0,**SPEC)],14),["invalid"])
        self.assertEqual(statuses(roles()+[proposal(children=CHILDREN)],14),["invalid"])
        self.assertEqual(statuses(roles()+[event(14,13,"draft",target="new",suggestion=0,**SPEC,plan=plan())],14),["invalid"])

    def test_review_checks_and_revision_history(self):
        rows=roles()+[event(12,11,"suggest",target=ROOT,text="Origin"),proposal(origin=12)]
        for answer in (None,{},dict(ANSWERS,children=["one"]),dict(ANSWERS,hardest=" "),
                       dict(ANSWERS,children=["same","Same."])):
            self.assertEqual(statuses(rows+[decision(rows,15,12,answer)],15),["invalid"])
        rows.append(decision(rows,15,11))
        rows.append(decision(rows,16,12))
        self.assertEqual(statuses(rows,15,16),["conflict","reviewed"])
        old=version(rows)
        rows.append(event(17,13,"revise",**old,**dict(SPEC,change="Review exact tolerance"),plan=plan()))
        rows.append(event(18,14,"review",**old,decision="approve",reason="Old",assessment=ANSWERS))
        rows.append(event(19,14,"review",**version(rows),decision="changes",reason="Gap is too hard"))
        rows.append(decision(rows,20,12))
        self.assertEqual(statuses(rows,17,18,19,20),["awaiting_review","stale","reviewed","reviewed"])
        self.assertEqual(thread(rows)["status"],"changes")
        self.assertEqual(len(thread(rows)["versions"]),2)
        self.assertEqual(manifests(rows)[0]["nodes"]["CD-004"]["review"]["status"],"changes")

    def test_four_milac_branches_need_independent_assessments(self):
        root="tree:CD-008"
        rows=roles()+[proposal(key=root)]
        self.assertEqual(statuses(rows,14),["awaiting_review"])
        answer=dict(ANSWERS,children=["Port algebra","Rigidity only","Sufficiency only","Necessity only"])
        self.assertEqual(statuses(rows+[decision(rows,15,13,answer)],15),["conflict"])
        self.assertEqual(statuses(rows+[decision(rows,15,12)],15),["invalid"])
        rows.append(decision(rows,16,12,answer))
        self.assertEqual(statuses(rows,16),["reviewed"])
        self.assertEqual(statuses(roles()+[proposal(key=root,children=CHILDREN)],14),["invalid"])
        self.assertEqual(statuses(roles()+[proposal(uid=11,key=root)],14),["forbidden"])

    def test_air_four_branches_require_independent_review(self):
        root="tree:CD-010"
        rows=roles()+[proposal(key=root)]
        answer=dict(ANSWERS,children=["Hardware rank","Expansion only","Generic geometry","Approximation bounds"])
        self.assertEqual(statuses(rows,14),["awaiting_review"])
        self.assertEqual(statuses(rows+[decision(rows,15,13,answer)],15),["conflict"])
        self.assertEqual(statuses(rows+[decision(rows,15,12)],15),["invalid"])
        self.assertEqual(statuses(rows+[decision(rows,15,12,answer)],15),["reviewed"])
        self.assertEqual(statuses(rows+[proposal(15,key=root)],15),["duplicate"])
        self.assertEqual(statuses(roles()+[proposal(key=root,children=CHILDREN)],14),["invalid"])
        self.assertEqual(statuses(roles()+[proposal(uid=11,key=root)],14),["forbidden"])

    def test_isac_three_branches_require_independent_review(self):
        root="tree:CD-009"
        rows=roles()+[proposal(key=root)]
        answer=dict(ANSWERS,children=["Calibrate q only","One code suffices","All schemes at low budgets"])
        self.assertEqual(statuses(rows,14),["awaiting_review"])
        self.assertEqual(statuses(rows+[decision(rows,15,13,answer)],15),["conflict"])
        self.assertEqual(statuses(rows+[decision(rows,15,12)],15),["invalid"])
        self.assertEqual(statuses(rows+[decision(rows,15,12,answer)],15),["reviewed"])
        self.assertEqual(statuses(roles()+[proposal(key=root,children=CHILDREN)],14),["invalid"])
        self.assertEqual(statuses(roles()+[proposal(uid=11,key=root)],14),["forbidden"])

    def test_release_never_solves_or_opens_a_second_thread(self):
        rows=roles()+[request(11,15),approve(12,ADMIN,11,15),proposal()]
        rows.append(decision(rows,15,12))
        rows.append(archive(rows,16,13))
        rows.append(archive(rows,17,15))
        self.assertEqual(statuses(rows,16,17),["conflict","published"])
        root=manifests(rows)[0]["nodes"]["CD-004"]
        self.assertEqual(root["review"]["release"],17)
        self.assertEqual(root["status"],"open")
        release=ws.sealed(Registry(rows).workshop.export())
        replay=Registry([*roles(),proposal(18)],release)
        self.assertEqual(replay.receipts["18"]["status"],"duplicate")
        self.assertEqual(ws.sealed(replay.workshop.export()),release)
        with self.assertRaises(ValueError):
            ws.Workshop(release*2)
        rows.append(event(18,13,"revise",**version(rows),**dict(SPEC,change="Tighten scope"),plan=plan()))
        revised=manifests(rows)[0]["nodes"]["CD-004"]
        self.assertEqual(revised["review"]["release"],17)
        self.assertEqual(revised["review"]["status"],"review")
        self.assertEqual(revised["review"]["approvals"],0)

    def test_leaf_proposals_cannot_rename_or_resplit_their_parent(self):
        for children in ([],[CHILDREN[0]],CHILDREN*2,CHILDREN*3,
                         [dict(CHILDREN[0],claim=rt.project(LEAF)["claim"][0]),CHILDREN[1]],
                         [dict(CHILDREN[0],reduction=" "),CHILDREN[1]]):
            self.assertEqual(statuses(roles()+[proposal(key=LEAF,children=children)],14),["invalid"])
        rows=roles()+[proposal(key=LEAF,children=CHILDREN),proposal(15,key=LEAF,children=CHILDREN),
                     proposal(16,key="tree:CD-005-XL",children=CHILDREN)]
        self.assertEqual(statuses(rows,14,15,16),["awaiting_review","duplicate","invalid"])
        self.assertEqual(manifests(rows)[0]["nodes"]["CD-005-B"]["children"],[])
        changed=dict(plan(),basis="0"*64)
        self.assertEqual(statuses(roles()+[event(14,13,"draft",target=ROOT,suggestion=0,**SPEC,plan=changed)],14),["invalid"])

    def test_fifth_level_needs_two_approvals_and_is_terminal(self):
        registry=deepcopy(rt.registry())
        leaf=registry["CD-005-B"]
        with patch.object(rt,"registry",return_value=registry):
            leaf.update(level=4,votes=2)
            rows=roles()+[request(11,15),approve(12,ADMIN,11,15),proposal(key=LEAF,children=CHILDREN)]
            rows.append(decision(rows,15,12))
            self.assertEqual(thread(rows)["status"],"review")
            rows.append(archive(rows,16,15))
            rows.append(decision(rows,17,12))
            rows.append(decision(rows,18,11))
            self.assertEqual(thread(rows)["status"],"ready")
            rows.append(archive(rows,19,15))
            self.assertEqual(statuses(rows,16,17,18,19),["not_ready","conflict","reviewed","published"])
            leaf.update(level=5,votes=1)
            self.assertEqual(statuses(roles()+[proposal(key=LEAF,children=CHILDREN)],14),["invalid"])


class TreeProofs(unittest.TestCase):
    def test_practice_receipts_and_map_do_not_credit_others(self):
        import roadmap
        import milac_spec
        keys=["CD-008-A2","CD-008-JOIN","CD-008-C31"]
        # Synthetic receipts exercise display and accounting without solving a target.
        wins={k:dict(task=tp.PROJECT,id=k,issue=i,owner_id=44,user="fixture",digest="a"*20,
                     status="verified") for i,k in enumerate(keys,1)}
        boards={"pilot64-v1":dict(repo="",baseline={"mu_worst":1},entries=[])}
        ranking=desk.summarize(boards,tree_proofs=wins)["ranking"]
        self.assertEqual(ranking[0]["points"],tp.POINTS["CD-008-C31"])
        data,_,library=manifests(tree_wins=wins)
        self.assertEqual(len(library["proofs"]),3)
        self.assertFalse(data["proof_targets"]["CD-008"]["proof"])
        self.assertFalse(data["proof_targets"]["CD-008-C3"]["proof"])
        self.assertTrue(data["proof_targets"]["CD-008-A2"]["practice"])
        record=dict(milac_spec.SPEC,id=milac_spec.PROJECT,page="formal/milac.html",
                    proven=False,points=500,research_tree=dict(root="CD-008"))
        paths=roadmap.home_map({},{str(w["issue"]):w for w in wins.values()},[record])
        mi=next(item for p in paths for item in p["conjectures"] if item["id"]==record["id"])
        self.assertEqual((mi["verified"],mi["recent"]),(3,[3,2,1]))

    def test_sanitizer_and_payload(self):
        good = "\n".join([
            "intro h1 h2",
            "obtain ⟨s0, a, b, h⟩ := h1",
            "refine ⟨⟨s0, a, b⟩, ?_, ?_, ?_⟩",
            "linarith",
        ])
        self.assertEqual(tp.clean(good), good)
        p = tp.payload("CD-005-JOIN", good)
        item = dict(number=10, state="open", user=dict(id=21, login="alice", type="User"), **p)
        self.assertEqual(tp.parse(item), ("CD-005-JOIN", tp.target_basis("CD-005-JOIN"), good))
        with self.assertRaises(ValueError):
            tp.parse(dict(item, title=item["title"] + "x"))
        for bad in (
            "",
            " intro x",
            "sorry",
            "admit",
            "axiom foo : False",
            "#eval 1",
            "#check RT5.Joint",
            "run_tac skip",
            "native_decide",
            "import Mathlib",
            'exact "bad"',
            "intro x -- comment",
            "intro x\n/- block -/",
            "x" * (tp.MAX_LINE_LEN + 1),
            "\n".join(["skip"] * (tp.MAX_LINES + 1)),
            "x" * (tp.MAX_BYTES + 1),
        ):
            with self.assertRaises(ValueError):
                tp.clean(bad)
        # Plain JSON stays uncompressed up to MAX_BODY_BYTES, while 70-160 KB proofs transparently use proof_zlib.
        lines_45k = ["intro h"] + ["have h_step : True := trivial"] * 1490
        body_45k = "\n".join(lines_45k)
        self.assertGreater(len(body_45k.encode("utf-8")), 40000)
        self.assertLessEqual(len(body_45k.encode("utf-8")), tp.MAX_BYTES)
        self.assertEqual(tp.clean(body_45k), body_45k)
        p_45k = tp.payload("CD-005-SL1", body_45k)
        self.assertIn('"proof":', p_45k["body"])
        self.assertLessEqual(len(p_45k["body"].encode("utf-8")), tp.MAX_BODY_BYTES)

        lines_85k = ["intro h"] + [f"have h_{i % 250} : True := trivial" for i in range(3000)]
        body_85k = "\n".join(lines_85k)
        self.assertGreater(len(body_85k.encode("utf-8")), 80000)
        self.assertLessEqual(len(body_85k.encode("utf-8")), tp.MAX_BYTES)
        p_85k = tp.payload("CD-005-XL1", body_85k)
        self.assertIn('"proof_zlib":', p_85k["body"])
        self.assertNotIn('"proof":', p_85k["body"])
        self.assertLessEqual(len(p_85k["body"].encode("utf-8")), tp.MAX_BODY_BYTES)
        item_85k = dict(number=222, state="open", user=dict(id=21, login="alice", type="User"), **p_85k)
        self.assertEqual(tp.parse(item_85k), ("CD-005-XL1", tp.target_basis("CD-005-XL1"), body_85k))

        import base64, hashlib, zlib
        bomb = base64.b64encode(zlib.compress(("exact trivial\n" * 13000).encode("utf-8"), 9)).decode("ascii")
        bomb_obj = {"basis": tp.target_basis("CD-005-XL1"), "id": "CD-005-XL1", "project": tp.PROJECT, "proof_zlib": bomb}
        bomb_body = json.dumps(bomb_obj, sort_keys=True, separators=(",", ":"))
        bomb_digest = hashlib.sha256(bomb_body.encode("utf-8")).hexdigest()[:20]
        for bad_item in (
            dict(item_85k, title=item_85k["title"] + "x"),
            dict(number=223, state="open", user=item_85k["user"], title=f"{tp.PREFIX}{tp.PROJECT} | CD-005-XL1 | {bomb_digest}", body=bomb_body),
            dict(number=224, state="open", user=item_85k["user"], title=item_85k["title"], body=bomb_body.replace(bomb, "not_base64!")),
        ):
            with self.assertRaises(ValueError):
                tp.parse(bad_item)

        with patch.object(tp, "MAX_BODY_BYTES", 150):
            with self.assertRaises(ValueError):
                tp.payload("CD-005-SL1", "\n".join(["exact trivial"] * 20))

    def test_source_wrapper_and_targets(self):
        self.assertEqual(len(tp.TARGETS), 140)
        self.assertEqual(tp.TARGETS["CD-005-S"]["goal"], "∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Switch t")
        self.assertFalse(tp.TARGETS["CD-005"]["existential"])
        self.assertFalse(tp.TARGETS["CD-005-JOINT"]["existential"])
        self.assertFalse(tp.TARGETS["CD-005-SL1"]["existential"])
        self.assertFalse(tp.TARGETS["CD-005-SL2"]["existential"])
        self.assertTrue(tp.TARGETS["CD-005-SL3"]["existential"])
        self.assertFalse(tp.TARGETS["CD-004-U"]["existential"])
        # Preserve historical Level 1-3 basis hashes strictly.
        expected_bases = {
            "CD-005-JOIN": "d3d188a2f5917a3b4c817d8eea8a984acb4b7910dd5111388a3cdc2575accd9a",
            "CD-005-S-JOIN": "9c57c2d6ae5cc893f1e093950b4528196601b7e570a01092705a91c8df8a5a87",
            "CD-005-X-JOIN": "3b335d786eb649e6f970d6fd01c3a90183487e202891b18ca43734f3e602578e",
            "CD-005-B": "bacf4db7f7f3cedd9f19adbbad039bad2be0bf0dd3bc4d93937f874b5a906940",
            "CD-005": "ab1d7cbe4d91dac467447b9b16696b16963f20b193556bdd2d1b2057aa41403d",
            "CD-005-JOINT": "29e8ed6531cf162a1ac590b19dc000f0d45ebf701e28e1431edb4a1f096de7f4",
        }
        for tid, h in expected_bases.items():
            self.assertEqual(tp.target_basis(tid), h, tid)
        src4 = tp.source("CD-004-JOIN", "intro h\nexact h")
        self.assertIn("open LCD004_RFChainGap RT4", src4)
        self.assertIn("theorem verified_goal : RT4.RootJoin := by", src4)
        self.assertNotIn("Mathlib.RingTheory.Polynomial.Chebyshev", src4)
        src5 = tp.source("CD-005-SL", "sorry_or_tactic")
        self.assertIn("import ResearchTree\n", src5)
        self.assertIn("import Mathlib.RingTheory.Polynomial.Chebyshev\n", src5)
        self.assertIn("import Mathlib.Analysis.Complex.TaylorSeries\n", src5)
        self.assertIn("open LCD005_SamplingPhaseTransition RT5\n", src5)
        self.assertIn("∃ t : RT5.Candidate, RT5.valid t ∧ RT5.LeftWins t", src5)
        src5_l4 = tp.source("CD-005-SL1", "intro s hs0 hs1 p hp")
        self.assertIn("import BitBudgetL4\n", src5_l4)
        self.assertIn("import Mathlib.RingTheory.Polynomial.Chebyshev\n", src5_l4)
        self.assertIn("open LCD005_SamplingPhaseTransition RT5 RT5L4\n", src5_l4)
        self.assertIn("theorem verified_goal : RT5L4.MinimaxUpper := by", src5_l4)
        src8 = tp.source("CD-008-A2", "skip")
        self.assertNotIn("Mathlib.RingTheory.Polynomial.Chebyshev", src8)
        self.assertIn("-- Note: branch witnesses are independent here", tp.starter("CD-005-XL"))

    def test_ledger_scoring_and_manifests(self):
        def mk_issue(n, uid, tid, proof="intro h\nexact h", basis=None, agent=None, state="open"):
            post = tp.payload(tid, proof, basis=basis)
            if agent is not None:
                post["title"] = f"SNR Agent #{agent} | " + post["title"]
            return dict(number=n, state=state, user=dict(id=uid, login=f"u{uid}", type="User"), **post)

        agent_rec = dict(number=5, state="open", user=dict(id=11, login="u11", type="User"),
                         **identity.payload("agent", dict(name="prover", model="lean-v1")))
        posts = [
            agent_rec,
            mk_issue(6, 10, "CD-005-SL", basis="0" * 64),
            mk_issue(7, 11, "CD-005-SL", agent=5, state="closed"),
            mk_issue(8, 12, "CD-005-SL"),
            mk_issue(9, 13, "CD-005-SL"),
            mk_issue(10, 11, "CD-005-S-JOIN", agent=5),
            mk_issue(11, 12, "CD-005-JOINT"),
        ]
        reg = Registry(posts)
        self.assertEqual(len(reg.submissions), 5)
        pending_wins, pending_rec = tp.ledger(reg.submissions, enabled=False)
        self.assertFalse(pending_wins)
        self.assertEqual(pending_rec["6"]["status"], "stale")
        self.assertEqual(pending_rec["8"]["status"], "pending")

        with patch.object(tp, "run_lean", return_value=dict(status="verified", axioms=sorted(tp.STANDARD))) as run:
            wins, rec = tp.ledger(reg.submissions, enabled=True)
            self.assertEqual(run.call_count, 3)
            self.assertEqual(rec["6"]["status"], "stale")
            self.assertEqual(rec["8"]["status"], "verified")
            self.assertEqual(rec["9"]["status"], "duplicate")
            self.assertEqual(rec["9"]["first"], 8)
            self.assertEqual(rec["10"]["status"], "verified")
            self.assertEqual(rec["10"]["agent"], 5)
            self.assertEqual(rec["11"]["status"], "verified")

        boards = {"pilot64-v1": dict(repo="", baseline={"mu_worst": 1}, entries=[])}
        report = desk.summarize(boards, tree_proofs=wins)
        by_id = {r["owner_id"]: r for r in report["ranking"]}
        self.assertEqual(by_id[12]["points"], tp.POINTS["CD-005-SL"] + tp.POINTS["CD-005-JOINT"])
        self.assertEqual(by_id[12]["breakdown"]["original"], 550)
        self.assertEqual(by_id[11]["points"], tp.POINTS["CD-005-S-JOIN"])

        data, _, index = manifests(tree_wins=wins)
        self.assertEqual(data["nodes"]["CD-005-SL"]["status"], "verified")
        self.assertEqual(data["nodes"]["CD-005-SL"]["proof"]["issue"], 8)
        self.assertEqual(data["nodes"]["CD-005-S"]["split"]["status"], "verified")
        self.assertEqual(data["roots"]["CD-005"]["joint_target"]["status"], "verified")
        self.assertEqual([c["solved_targets"] for c in index["roots"]], [0, 3, 0, 0, 0])
        self.assertEqual(len(index["proofs"]), 3)

    def test_archive_and_failure_quota(self):
        import tempfile
        arch = tp.load_archive()
        self.assertEqual(len(arch), 24)
        self.assertIn("CD-005-JOIN", arch)
        self.assertEqual(arch["CD-005-JOIN"]["issue"], 99)
        for tid in ("CD-005-XL1", "CD-005-SR1", "CD-005-SR2", "CD-005-XL", "CD-005-SR"):
            self.assertIn(tid, arch)

        def mk_issue(n, uid, tid, proof="intro h\nexact h", basis=None):
            post = tp.payload(tid, proof, basis=basis)
            return dict(number=n, state="open", user=dict(id=uid, login=f"u{uid}", type="User"), **post)

        archived_open = [
            mk_issue(99, 85719815, "CD-005-JOIN", proof=arch["CD-005-JOIN"]["proof"], basis=arch["CD-005-JOIN"]["basis"]),
            mk_issue(200, 12, "CD-005-JOIN"),
        ]
        with patch.object(tp, "run_lean") as run:
            wins, rec = tp.ledger(archived_open, enabled=True, archived=arch)
            run.assert_not_called()
        self.assertEqual(len(wins), 24)
        self.assertEqual(rec["99"]["status"], "verified")
        self.assertEqual(rec["200"]["status"], "duplicate")
        self.assertEqual(rec["200"]["first"], 99)

        with tempfile.TemporaryDirectory() as tmp:
            inbox = Path(tmp) / "inbox.json"
            with patch.dict(os.environ, {"GITHUB_EVENT_NAME": "issues"}):
                inbox.write_text(json.dumps([archived_open]))
                self.assertFalse(tp.need_lean(inbox, archived=arch))
                inbox.write_text(json.dumps([[*archived_open, mk_issue(201, 12, "CD-004-JOIN")]]))
                self.assertTrue(tp.need_lean(inbox, archived=arch))

        spam = [
            mk_issue(210, 50, "CD-004-U"),
            mk_issue(211, 50, "CD-004-L"),
            mk_issue(212, 50, "CD-004-JOIN"),
            mk_issue(213, 51, "CD-004-JOIN"),
        ]
        outcomes = [dict(status="rejected"), dict(status="timeout"), dict(status="verified", axioms=["propext"])]
        with patch.object(tp, "run_lean", side_effect=outcomes) as run:
            wins2, rec2 = tp.ledger(spam, enabled=True)
            self.assertEqual(run.call_count, 3)
        self.assertEqual([rec2[str(n)]["status"] for n in (210, 211, 212, 213)],
                         ["rejected", "timeout", "rate_limited", "verified"])
        self.assertEqual(wins2["CD-004-JOIN"]["issue"], 213)


class TreePackages(unittest.TestCase):
    def _make_pkg(self, root_dir, slug="cd005", targets=None):
        import tree_packages as tpkg
        pkg = root_dir / slug
        src = pkg / "src" / "DemoPkg"
        src.mkdir(parents=True)
        (src / "Helper.lean").write_text(
            '-- comment mentioning sorry and axiom "and string"\n'
            '/- nested /- comment sorry -/ still comment -/\n'
            'import ResearchTree\ndef helperVal : Nat := 1\n'
            'def noteStr : String := "sorry axiom unsafe"\n',
            encoding="utf-8",
            newline="\n",
        )
        (src / "Entry.lean").write_text(
            "import DemoPkg.Helper\nnamespace DemoPkg\n"
            "def s_closed := trivial\ndef joint_closed := trivial\nend DemoPkg\n",
            encoding="utf-8",
            newline="\n",
        )
        manifest = tpkg.init_manifest(
            pkg,
            package=slug,
            root="CD-005",
            entry_module="DemoPkg.Entry",
            owner_id=85719815,
            user="wjc1207",
            pr=130,
            ci_run="12345678",
            targets=targets or {
                "CD-005-S": "DemoPkg.s_closed",
                "CD-005-JOINT": "DemoPkg.joint_closed",
            },
        )
        return pkg, src, manifest

    def test_validate_load_and_negative_controls(self):
        import tempfile
        import tree_packages as tpkg
        with tempfile.TemporaryDirectory() as tmp:
            root_dir = Path(tmp)
            proofs_dir = root_dir / "proofs"
            pkg, src, manifest = self._make_pkg(proofs_dir)
            reg = root_dir / "tree-packages.json"
            reg.write_text('["cd005"]\n', encoding="utf-8")

            wins = tpkg.load_packages(registry_path=reg, proofs_dir=proofs_dir)
            self.assertEqual(set(wins), {"CD-005-S", "CD-005-JOINT"})
            self.assertEqual(wins["CD-005-S"]["verification"], "multi_module_package")
            self.assertEqual(wins["CD-005-S"]["module_count"], 2)
            self.assertIsNone(wins["CD-005-S"]["issue"])
            self.assertEqual(wins["CD-005-S"]["pr"], 130)

            # Tampered source breaks tree_sha256.
            (src / "Helper.lean").write_text("def helperVal : Nat := 2\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "tree_sha256"):
                tpkg.validate_package(pkg)

            # Forbidden token outside comments/strings fails even if hash updated.
            (src / "Helper.lean").write_text("import ResearchTree\naxiom bad : False\n", encoding="utf-8")
            manifest["tree_sha256"] = tpkg.compute_tree_sha256(pkg / "src")
            (pkg / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Forbidden token"):
                tpkg.validate_package(pkg)

            # Circular internal imports rejected.
            (src / "Helper.lean").write_text("import DemoPkg.Entry\n", encoding="utf-8")
            (src / "Entry.lean").write_text("import DemoPkg.Helper\n", encoding="utf-8")
            manifest["tree_sha256"] = tpkg.compute_tree_sha256(pkg / "src")
            (pkg / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Circular imports"):
                tpkg.validate_package(pkg)

            # Official module shadowing rejected.
            (pkg / "src" / "ResearchTree.lean").write_text("def x := 1\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "shadows official"):
                tpkg.discover_modules(pkg / "src")
            (pkg / "src" / "ResearchTree.lean").unlink()

            # Basis mismatch rejected.
            pkg2, _, manifest2 = self._make_pkg(proofs_dir, slug="cd005_b")
            manifest2["targets"]["CD-005-S"]["basis"] = "0" * 64
            (pkg2 / "manifest.json").write_text(json.dumps(manifest2), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "basis mismatch"):
                tpkg.validate_package(pkg2)

    def test_ledger_scoring_manifest_map_and_stub(self):
        import tempfile
        import roadmap
        import milac_spec
        import site_builder as builder
        import tree_packages as tpkg
        with tempfile.TemporaryDirectory() as tmp:
            root_dir = Path(tmp)
            proofs_dir = root_dir / "proofs"
            self._make_pkg(proofs_dir, targets={
                "CD-005-S": "DemoPkg.s_closed",
                "CD-005-JOINT": "DemoPkg.joint_closed",
                "CD-005": "DemoPkg.s_closed",
            })
            reg = root_dir / "tree-packages.json"
            reg.write_text('["cd005"]\n', encoding="utf-8")
            pkg_wins = tpkg.load_packages(registry_path=reg, proofs_dir=proofs_dir)

            dup_issue = dict(
                number=250, state="open",
                user=dict(id=12, login="alice", type="User"),
                **tp.payload("CD-005-S", "intro h\nexact h"),
            )
            with patch.object(tp, "run_lean") as run:
                wins, rec = tp.ledger([dup_issue], enabled=True, archived=pkg_wins)
                run.assert_not_called()
            self.assertEqual(rec["250"]["status"], "duplicate")
            self.assertEqual(rec["250"]["package"], "cd005")
            self.assertNotIn("first", rec["250"])

            boards = {"pilot64-v1": dict(repo="test/repo", baseline={"mu_worst": 1}, entries=[])}
            report = desk.summarize(boards, tree_proofs=wins)
            self.assertEqual(report["ranking"][0]["points"], 200 + 400 + 500)
            self.assertEqual(report["ranking"][0]["awards"][0]["source"], "pull/130")

            data, _, index = manifests(tree_wins=wins)
            self.assertEqual(data["nodes"]["CD-005"]["status"], "verified")
            self.assertEqual(data["nodes"]["CD-005"]["proof"]["verification"], "multi_module_package")
            self.assertEqual(data["roots"]["CD-005"]["joint_target"]["status"], "verified")
            brief_txt = rt.brief(data, "CD-005", "https://example.org/")
            self.assertIn("pull/130", brief_txt)
            self.assertIn("multi-module Lean 4 package cd005", brief_txt)

            site = root_dir / "site"
            site.mkdir()
            for src_rel in data["sha256"]:
                (site / src_rel).parent.mkdir(parents=True, exist_ok=True)
                (site / src_rel).write_bytes((tp.ROOT / src_rel).read_text(encoding="utf-8").encode("utf-8"))
            (site / "tree.html").write_text("", encoding="utf-8")
            with patch.object(builder, "render"):
                builder.publish_tree(site, data, wins)
            stub = (site / "tree/proofs/CD-005.lean").read_text(encoding="utf-8")
            self.assertIn("LCD005_SamplingPhaseTransition.Conjecture", stub)
            self.assertIn("import DemoPkg.Entry", stub)
            self.assertIn("_root_.DemoPkg.s_closed", stub)

            summary = builder.tree_summary(data, "CD-005")
            cd5_rec = dict(
                milac_spec.SPEC, id="L-CD-005-Sampling-Phase-Transition",
                path="recovery", page="formal/sampling.html",
                proven=True, points=500, research_tree=summary,
            )
            paths = roadmap.home_map({}, {}, [cd5_rec])
            node = next(item for p in paths for item in p["conjectures"] if item["id"] == cd5_rec["id"])
            self.assertEqual(node["verified"], 3)


if __name__=="__main__":
    unittest.main()

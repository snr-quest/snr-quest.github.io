"""Research Tree constraints and synthetic GitHub review replay. No external writes."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
from identity import Registry
from test_identity import ADMIN, approve, request
from test_workshop import SPEC, event, roles, thread, statuses
import library
import research_tree as rt
from tree_spec import NODES, SPLITS, ROOTS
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


def manifests(rows=(),proofs=None):
    book=library.manifest({}, {}, proofs or {}, "test/repo", "preview")
    data,links=rt.manifest(book,Registry(rows).workshop.export())
    return data,book,links


class Structure(unittest.TestCase):
    def test_proposals_are_open_and_prerequisites_are_external(self):
        data,book,index=manifests()
        self.assertEqual(len(data["nodes"]),15)
        self.assertEqual(len(data["prerequisites"]),16)
        self.assertEqual(len(SPLITS),6)
        self.assertFalse(set(data["prerequisites"]) & set(data["nodes"]))
        self.assertFalse(any(c["verified"] for c in index["roots"]))
        self.assertEqual(data["roots"]["CD-005"]["joint"],"RT5.Joint")
        self.assertFalse(data["compiler_uses"])
        for n in data["nodes"].values():
            self.assertEqual(n["status"],"open")
            self.assertFalse(n["submissions"] or n["points"])
            self.assertEqual(n["level"],len(n["path"]))
            self.assertEqual(n["review"]["status"],"proposed" if n["children"] else "unsplit")
            self.assertIn(n["target"],rt.brief(data,n["id"],"https://example.org/"))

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
        self.assertEqual([c["verified"] for c in index["roots"]],[4,0])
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


if __name__=="__main__":
    unittest.main()

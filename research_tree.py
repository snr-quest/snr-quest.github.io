"""Research Tree. Separate the mathematical plan, editorial decisions and proof evidence."""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import unicodedata
from collections import Counter

import conjectures
import ed_tasks
from activity import REPO
import tree_proofs
from tree_spec import EXTRA_TREE_SOURCES, ROOTS, CONTEXT, NODES, SPLITS, SOURCE, TREE_SOURCES, NAMESPACES
from tree_guides import GUIDES
import cd005_l4_spec

BASE = Path(__file__).resolve().parent
MAX_DEPTH = 5
PREFIX = "tree:"
RULES = dict(root_level=1, max_depth=MAX_DEPTH, min_children=2, max_children=4,
             split_role="maintainer", split_limit=1, votes=1, level_five_votes=2,
             points="scored", submissions=True, verification="lean_mathlib_sandbox",
             project=tree_proofs.PROJECT, prefix=tree_proofs.PREFIX)


def canonical(text):
    return "".join(c for c in unicodedata.normalize("NFKC", text).casefold()
                   if not c.isspace() and c not in ".,;。；，")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def bilingual(row, *keys):
    for name in keys:
        pair = row.get(name)
        require(isinstance(pair, (tuple, list)) and len(pair) == 2 and
                all(isinstance(s, str) and canonical(s) for s in pair), f"Missing {name}")


def validate(nodes, splits, roots=ROOTS):
    """A tree is single-parented. Prerequisites and compiler edges are never children."""
    table, parents, plans, targets, claims = {}, {}, {}, set(), set()
    for row in nodes:
        key = row["id"]
        require(re.fullmatch(r"CD-\d{3}(?:-[A-Z0-9]+)*", key) and key not in table, "Repeated or invalid node")
        require(row["target"] and row["target"] not in targets, "Repeated formal target")
        targets.add(row["target"])
        bilingual(row, "title", "claim", "reduction", "risk")
        for text in row["claim"]:
            token = canonical(text)
            require(token not in claims, "Repeated statement")
            claims.add(token)
        refs = row["prerequisites"]
        require(len(refs) == len(set(refs)) and set(refs) <= ed_tasks.TASKS.keys(), "Invalid prerequisite")
        table[key] = row
    for plan in splits:
        key, children = plan["parent"], plan["children"]
        require(key in table and key not in plans, "Unknown or already split parent")
        require(2 <= len(children) <= 4, "A split needs two to four children")
        bilingual(plan, "assembly", "hardest")
        require(plan["join"] and plan["join"] not in targets, "Repeated join")
        targets.add(plan["join"])
        plans[key] = plan
        for child in children:
            require(child in table and child not in roots and child not in parents and child != key,
                    "Unknown, repeated or shared child")
            parents[child] = key
    require(set(table) - set(parents) == set(roots), "Unexpected or missing root")
    tree = {}
    def visit(key, path):
        require(key not in tree, "Cycle or shared subtree")
        require(len(path) < MAX_DEPTH, "Tree exceeds five levels including its root")
        lineage = [*path, key]
        require(key == lineage[0] or key.startswith(lineage[0] + "-"), "Cross-tree child")
        plan = plans.get(key, {})
        meta = tree_proofs.TARGETS.get(key)
        extra = dict(
            points=meta["points"],
            submissions=True,
            proof_basis=tree_proofs.target_basis(key),
            proof_goal=meta["goal"],
            existential=meta["existential"],
            starter="tree/starters/" + key + ".lean",
        ) if meta else dict(points=0, submissions=False)
        tree[key] = dict(table[key], root=lineage[0], parent=parents.get(key), path=lineage,
                         level=len(lineage), children=plan.get("children", []), split=plan or None,
                         status="open", **extra)
        for c in tree[key]["children"]:
            visit(c, lineage)
    for root in roots:
        visit(root, [])
    require(len(tree) == len(table), "Unreachable cycle")
    return tree


def source_text(filename):
    return (BASE / filename).read_text(encoding="utf-8").rstrip() + "\n"


def definitions(source, *, aliases=False):
    """Extract the verbatim declarations in these statement-only modules for side-by-side review."""
    rows = {}
    # Include coordinate types for the newer trees without changing historical digests.
    kinds = "def|structure|abbrev" if aliases else "def|structure"
    pattern = rf"^(?:{kinds}) (\w+)\b.*?(?=\n(?:\n|end |(?:{kinds}) |/--|#)|\Z)"
    for match in re.finditer(pattern, source, re.M | re.S):
        require(match[1] not in rows, "Ambiguous Lean declaration")
        rows[match[1]] = match[0].rstrip()
    return rows


def related_defs(local, targets):
    """Include referenced helpers in the digest, without invalidating unrelated sibling reviews."""
    bound = {}
    pending = list(targets)
    while pending:
        key = pending.pop()
        if key in bound:
            continue
        require(key in local, "Missing Lean obligation "+key)
        bound[key] = local[key]
        pending.extend((set(re.findall(r"\w+", local[key])) & local.keys()) - bound.keys())
    return bound


@lru_cache(maxsize=1)
def registry():
    tree = validate(NODES, SPLITS)
    all_sources = list(dict.fromkeys([*TREE_SOURCES.values(),
                                      *(s for seq in EXTRA_TREE_SOURCES.values() for s in seq)]))
    modules = {src:source_text(src) for src in all_sources}
    for src, lean in modules.items():
        expected = {t["decl"] for t in tree_proofs.TARGETS.values()
                    if t["id"] not in ROOTS and tree_proofs.target_source(t["id"]) == src}
        for cmd in ("check", "print axioms"):
            tags = re.findall(r"^#" + cmd + r" (\S+)$", lean, re.M)
            require(len(tags) == len(expected) and set(tags) == expected, "Target inventory differs in "+src)
        require(not re.search(r"\b(?:theorem|lemma|axiom|sorry|admit|unsafe|opaque|instance)\b", lean),
                "Only statement definitions belong in this module")
    require({ref for n in NODES for ref in n["prerequisites"]} == set(ed_tasks.TASKS),
            "Unassigned prerequisite")
    for root, project in ROOTS.items():
        route = conjectures.links(project)
        require(tree[root]["target"] == route["target"], "Broken original target")
        ns = NAMESPACES[root]
        lean = modules[TREE_SOURCES[root]]
        fragment = lean.split("namespace " + ns + "\n", 1)[1].split("\nend " + ns, 1)[0]
        original = source_text(route["statement"])
        bind_aliases = ns in ("RT9", "RT10")
        local = definitions(fragment, aliases=bind_aliases)
        if ns == "RT5":
            l4_lean = modules[cd005_l4_spec.SOURCE]
            l4_frag = l4_lean.split("namespace " + cd005_l4_spec.NAMESPACE + "\n", 1)[1].split("\nend " + cd005_l4_spec.NAMESPACE, 1)[0]
            local_l4 = definitions(l4_frag)
            require(not (local.keys() & local_l4.keys()), "Overlapping RT5 and RT5L4 declarations")
            defs_pool = {**local, **local_l4}
        else:
            local_l4 = {}
            defs_pool = local
        original_defs = definitions(original, aliases=bind_aliases)
        original_goal = original_defs["Conjecture"]
        bodies = set()
        for n in tree.values():
            if n["root"] != root or not n["parent"]:
                continue
            name = n["target"].split(".", 1)[1]
            require(name in defs_pool, "Missing child statement")
            body = "".join(defs_pool[name].split(":=",1)[-1].split())
            require(body not in bodies and "Conjecture" not in body, "Repeated or circular Lean target")
            bodies.add(body)
        for key, row in tree.items():
            if row["root"] != root:
                continue
            require(all(root in ("CD-004","CD-005") and ed_tasks.TASKS[e]["group"] // 2 == int(root == "CD-005")
                        for e in row["prerequisites"]), "Prerequisite attached to the wrong case")
            # Bind the full route, immediate child statements, join and shared definitions.
            direct = [n for n in NODES if n["id"] in row["path"] + row["children"]]
            names = [n["target"].split(".", 1)[1] for n in direct if n["id"] != root]
            own_name = "Conjecture" if key == root else row["target"].split(".", 1)[1]
            declarations = [original_goal if key == root else defs_pool[own_name]]
            if ns in ("RT8", "RT9", "RT10"):
                # Short leaf tasks should expose their own definitions without importing siblings.
                own = own_name
                defs = {**original_defs, **local}
                used = related_defs(defs, [own])
                declarations.extend(text for name,text in defs.items() if name != own and name in used)
            if "alongGaps" in declarations[0]:
                declarations.append(local["alongGaps"])
            if ns == "RT5":
                if own_name in local_l4:
                    used_l4 = related_defs(local_l4, [own_name])
                    declarations.extend(text for name,text in local_l4.items()
                                        if name != own_name and name in used_l4 and text not in declarations)
                names.extend(["valid","Joint"])
                declarations.append(definitions(original)["sideLimit"] if key == root else local["near"])
                declarations.extend([local["valid"],local["Joint"]])
            if row["split"]:
                name = row["split"]["join"].split(".", 1)[1]
                names.append(name)
                declarations.append(defs_pool[name])
                if ns == "RT5" and name in local_l4:
                    for text in related_defs(local_l4, [name]).values():
                        if text not in declarations:
                            declarations.append(text)
                if ns in ("RT8", "RT9", "RT10"):
                    children = [tree[c]["target"].split(".")[-1] for c in row["children"]]
                    result = row["target"].removeprefix(ns+".")
                    expected = " → ".join([*children, result])
                    require(" ".join(local[name].split(":=",1)[1].split()) == expected,
                            "Join premises do not match the proposed split at "+key)
            row["declarations"] = declarations
            row["tree_source"] = tree_proofs.target_source(key)
            row["basis"] = digest([original, related_defs(defs_pool, names), CONTEXT[root],
                                   row["path"], direct, row["split"]])
            row["votes"] = 2 if row["level"] == MAX_DEPTH - 1 else 1
            row["page"] = "tree/index.html?node=" + key
            row["brief"] = "tree/" + key + ".txt"
            row["workshop"] = "workshop/index.html?target=" + PREFIX + key
    return tree


def project(target):
    if isinstance(target, str) and target.startswith(PREFIX):
        return registry().get(target[len(PREFIX):])
    return None


def workshop_projects():
    tree = registry()
    return [dict(id=PREFIX + k, code=k, title=n["title"], page=n["page"], basis=n["basis"],
                 level=n["level"], votes=n["votes"], question=n["claim"], scope=CONTEXT[n["root"]],
                 protocol=TREE_SOURCES[n["root"]] + " · " + n["target"], contribution=n["reduction"],
                 validation=n["risk"], split=n["split"],
                 children=[{field:tree[c][field] for field in ("id","claim","reduction")} for c in n["children"]])
            for k,n in tree.items()]


def target_page(tid):
    parent = tree_proofs.TARGETS[tid]["node"]
    return "tree/index.html?node=" + parent + ("&target=" + tid if tid != parent else "")


def manifest(book, workshop, tree_wins=None):
    drafts = {t["target"]: t for t in workshop["threads"] if t["target"].startswith(PREFIX)}
    suggestions = Counter(s["target"] for s in workshop.get("suggestions", []))
    proven = {r["id"]: r for r in book["lemmas"] if r["id"] in ed_tasks.TASKS}
    tree_wins = tree_wins or {}

    def proof_record(target_id):
        win = tree_wins.get(target_id)
        if not win:
            return None
        rec = dict(id=target_id, issue=win.get("issue"), user=win["user"], owner_id=win["owner_id"],
                   agent=win.get("agent"), digest=win["digest"], axioms=win.get("axioms", []),
                   points=tree_proofs.POINTS[target_id], proof="tree/proofs/" + target_id + ".lean",
                   verification=win.get("verification", "lean_mathlib_sandbox"))
        if win.get("package"):
            rec.update(package=win["package"], package_path=win["package_path"],
                       entry_module=win["entry_module"], term=win["term"],
                       module_count=win["module_count"])
            if win.get("pr") is not None:
                rec["pr"] = win["pr"]
            if win.get("ci_run"):
                rec["ci_run"] = win["ci_run"]
        return rec

    nodes, prerequisites, links = {}, {}, []
    for key, n in registry().items():
        review = dict(status="proposed" if n["split"] else "unsplit", approvals=0,
                      suggestions=suggestions[PREFIX + key])
        thread = drafts.get(PREFIX + key)
        if thread:
            head = thread["versions"][-1]
            current = head.get("plan", {}).get("basis") == n["basis"]
            review.update(issue=thread["issue"], version=len(thread["versions"]), digest=head["digest"],
                          status=thread["status"] if current else "stale",
                          approvals=sum(r["decision"] == "approve" for r in head["reviews"]) if current else 0)
            for v in reversed(thread["versions"]):
                if "publication" in v and v.get("plan", {}).get("basis") == n["basis"]:
                    review["release"] = v["publication"]["issue"]
                    break
        node_proof = proof_record(key)
        split_data = n["split"]
        if split_data:
            jid = tree_proofs.join_id(key)
            join_proof = proof_record(jid)
            split_data = dict(
                split_data,
                join_id=jid,
                join_points=tree_proofs.POINTS[jid],
                join_basis=tree_proofs.target_basis(jid),
                join_goal=tree_proofs.TARGETS[jid]["goal"],
                join_starter="tree/starters/" + jid + ".lean",
                proof=join_proof,
                status="verified" if join_proof else "open",
            )
        # Keep the workshop's hashed proposal intact. Its original "still open"
        # phrases are not evidence about a later build.
        if key == "CD-005":
            n = dict(n,claim=(n["claim"][0].removesuffix("RT5.Joint 的共同见证尚未找到。"),
                              n["claim"][1].removesuffix(" The shared witness in RT5.Joint remains open.")))
            if tree_wins.get("CD-005-JOINT"):
                split_data["hardest"]=GUIDES["CD-005-JOINT"][1]
                if not split_data["proof"]:
                    split_data["assembly"]=GUIDES["CD-005-JOIN"][1]
        nodes[key] = dict(n, split=split_data, proof=node_proof, submissions=not node_proof,
                          status="verified" if node_proof else "open", review=review)
        for e in n["prerequisites"]:
            links.append(dict(source=e, target=key, kind="prerequisite"))
    for e, task in ed_tasks.TASKS.items():
        prerequisites[e] = dict(id=e, title=task["title"], page="formal/edges.html?id="+e,
                                library="library/index.html?lemma="+e+"#records",
                                nodes=[r["target"] for r in links if r["source"] == e],
                                evidence=proven.get(e))
    proof_targets = {}
    require(set(GUIDES) == set(tree_proofs.TARGETS), "One reader guide required per Lean goal")
    for tid, row in tree_proofs.TARGETS.items():
        pr = proof_record(tid)
        proof_targets[tid] = dict(
            id=tid, root=row["root"], node=row["node"], kind=row["kind"],
            page=target_page(tid), brief="tree/"+tid+".txt",
            question=GUIDES[tid][0], scope=GUIDES[tid][1],
            decl=row["decl"], goal=row["goal"], points=row["points"], practice=row["points"]==0,
            existential=row["existential"], title=list(row["title"]),
            source=tree_proofs.target_source(tid),
            basis=tree_proofs.target_basis(tid),
            starter="tree/starters/" + tid + ".lean",
            proof=pr, status="verified" if pr else "open", submissions=not pr,
        )
    uses = [r for r in book["edges"] if r["kind"] == "lean" and r["target"] in proven]
    roots, cards = {}, []
    for key, project_id in ROOTS.items():
        route = conjectures.links(project_id)
        root_entry = dict(project=project_id, context=CONTEXT[key], original=route["page"],
                          tree_source=TREE_SOURCES[key],
                          extra_tree_sources=list(EXTRA_TREE_SOURCES.get(key, ())),
                          proof_sources=list(tree_proofs.proof_sources(key)),
                          source=route["statement"], joint="RT5.Joint" if key == "CD-005" else None)
        if key == "CD-005":
            root_entry["joint_target"] = proof_targets["CD-005-JOINT"]
        roots[key] = root_entry
        subtree = [r for r in nodes.values() if r["root"] == key]
        root_targets = [t for t in proof_targets.values() if t["root"] == key]
        refs = sorted({e for r in subtree for e in r["prerequisites"]})
        cards.append(dict(id=key, title=nodes[key]["title"], page=nodes[key]["page"],
                          original=route["page"], tree_source=TREE_SOURCES[key],
                          depth=max(n["level"] for n in subtree), nodes=len(subtree),
                          solved_targets=sum(1 for t in root_targets if t["proof"]),
                          total_targets=len(root_targets),
                          prerequisites=refs, verified=sum(e in proven for e in refs),
                          direct_uses=sum(edge["target"] in refs for edge in uses)))
    tree_proof_list = [dict(t["proof"], node=t["node"], kind=t["kind"], title=t["title"], page=t["page"])
                       for t in proof_targets.values() if t["proof"]]
    library = dict(manifest="tree/index.json", roots=cards, links=links, proofs=tree_proof_list)
    proof_limits = dict(max_bytes=tree_proofs.MAX_BYTES, max_body_bytes=tree_proofs.MAX_BODY_BYTES,
                        max_lines=tree_proofs.MAX_LINES, max_line_len=tree_proofs.MAX_LINE_LEN,
                        compression="zlib+base64", project=tree_proofs.PROJECT,
                        prefix=tree_proofs.PREFIX, forbidden=sorted(tree_proofs.FORBIDDEN),
                        packages="tree-packages.json", package_guide="TREE_PACKAGES.md")
    tree = dict(version=2, revision=book["revision"], repo=book["repo"], rules=RULES,
                roots=roots, nodes=nodes, proof_targets=proof_targets, proof_limits=proof_limits,
                prerequisites=prerequisites, compiler_uses=uses,
                library="library/index.json", workshop="workshop.json", source=SOURCE,
                sha256={src:sha256(source_text(src).encode()).hexdigest()
                        for src in dict.fromkeys(s for r in roots.values() for s in r["proof_sources"])})
    return tree, library


def brief(data, key, site):
    lines = ["SNR Quest · Research Tree · " + (key or "index"), "Revision " + data["revision"],
             "Repository · https://github.com/" + REPO + ".git",
             "Lean 4.36.0 + Mathlib · independent proof goals (SNR Tree | tree-v1).",
             "First verified proof earns the listed points. Practice goals carry no points. Only maintainers can propose a split.",
             site+"tree/index.json", site+data["library"]]
    if key is None:
        lines.append("Choose one open target. Review verified targets without resubmitting.")
        for root in data["roots"]:
            lines += ["",root+" · "+site+data["roots"][root]["original"]]
            for pt in data["proof_targets"].values():
                if pt["root"]==root:
                    lines.append(f'{pt["id"]} · {pt["status"]} · {pt["points"]} pts · {pt["title"][1]} · '+site+pt["brief"])
        return "\n".join(lines)
    pt = data["proof_targets"][key]
    row = data["nodes"][pt["node"]]
    case = data["roots"][row["root"]]
    lines += ["", " → ".join(row["path"]), pt["decl"]+" · "+pt["title"][1], site+pt["page"],
              pt["question"][1], pt["scope"][1],
              "Exact goal · "+pt["goal"], "Target ID · "+key,
              "Proof status · "+pt["status"]+(" · Practice · no points" if pt["practice"] else
                                              " · Original "+str(pt["points"])+" pts"),
              "Proof starter · "+site+pt["starter"], "Proof basis · "+pt["basis"]]
    if pt["proof"]:
        pr = pt["proof"]
        if pr.get("issue") is not None:
            ref_url = f"https://github.com/{REPO}/issues/{pr['issue']}"
        elif pr.get("pr") is not None:
            ref_url = f"https://github.com/{REPO}/pull/{pr['pr']}"
        else:
            ref_url = f"https://github.com/{REPO}/tree/main/{pr['package_path']}"
        lines += ["Verified proof by @"+pr["user"]+" · "+site+pr["proof"], ref_url]
        if pr.get("verification") == "multi_module_package":
            lines.append(
                f"Verified from multi-module Lean 4 package {pr['package']} "
                f"({pr['package_path']}, {pr['module_count']} modules)."
            )
        lines.append("This goal already has a verified proof. Inspect the evidence. Do not resubmit.")
    else:
        cmd = "python -I tree_proofs.py check "+key+" proof.txt"
        lines += ["Check the published status and basis in tree/index.json before starting.",
                  "Prepare Mathlib with bash formal/mathlib_env.sh. Write only the tactic body to proof.txt.",
                  "Preserve the definitions, hypotheses and quantifier order. Work on this target only.",
                  "Local check · "+cmd,
                  "Only after explicit permission and a successful local check, submit at most once.",
                  "Public GitHub Issue · "+cmd+" --submit",
                  "Stop if another proof was accepted or the goal changed. Return the receipt link."]
    if pt["existential"]:
        lines.append("This target may choose its own valid t. The shared witness remains a separate requirement.")
    lines += ["", "Original problem and parent context", case["context"][1],
              "Parent node · "+row["claim"][1] if pt["kind"]!="node" else row["claim"][1],
              "Reduction · "+row["reduction"][1], "Unresolved risk · "+row["risk"][1],
              "Review status · "+row["review"]["status"], "Proposal SHA-256 · "+row["basis"],
              site+row["workshop"]+"#queue"]
    if case["joint"]:
        jt = data["proof_targets"]["CD-005-JOINT"]
        lines.append("Shared witness · CD-005-JOINT · "+jt["status"]+" · "+site+jt["brief"])
    for k in row["path"][:-1]:
        ancestor = data["nodes"][k]
        lines.append("Parent obligation · "+ancestor["target"]+" · "+ancestor["claim"][1])
        jp=data["proof_targets"][ancestor["split"]["join_id"]]
        lines.append("Ancestor join · "+jp["decl"]+" · "+jp["status"]+" · "+site+jp["brief"])
    if row["split"]:
        plan=row["split"]
        jp = data["proof_targets"][plan["join_id"]]
        lines += ["", "Assembly join · "+plan["join_id"]+" ("+plan["join"]+" · "+str(jp["points"])+" pts) · "+plan["status"],
                  "Join brief · "+site+jp["brief"], (jp["scope"] if jp["proof"] else plan["assembly"])[1],
                  plan["hardest"][1]]
        if key == "CD-005-JOIN":
            lines.append("Only RT5.Joint supplies the antecedent. Separate branch witnesses need not agree.")
        for child in row["children"]:
            c=data["nodes"][child]
            lines.append(c["target"]+" · "+c["claim"][1]+" · "+site+c["brief"])
    if row["prerequisites"]:
        lines.append("\nSuggested prerequisites only. They do not discharge this obligation.")
        for ref in row["prerequisites"]:
            lemma=data["prerequisites"][ref]
            evidence=lemma["evidence"]
            status="verified #"+str(evidence["issue"]) if evidence else "no verified record in this snapshot"
            lines.append(ref+" · "+lemma["title"][1]+" · "+status+" · "+site+lemma["page"])
    lines += ["\nStatement excerpts · definitions only", *row["declarations"]]
    lines.append("\nLean 4.36.0 + Mathlib v4.36.0 · source SHA-256")
    for src in case["proof_sources"]:
        lines.append(data["sha256"][src]+"  "+site+src)
    return "\n".join(lines)

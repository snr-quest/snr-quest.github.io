"""Trusted routing by fixed theorem ID. Submitted records cannot select Lean code."""
import mw_tasks
import crb_tasks
import es_tasks
import ed_tasks

PROJECTS = {p.PROJECT:p for p in (mw_tasks,crb_tasks,es_tasks,ed_tasks)}
BY_KEY = {key:p for p in PROJECTS.values() for key in p.TASKS}
TASKS = {key:p.TASKS[key] for key,p in BY_KEY.items()}
if len(TASKS) != sum(len(p.TASKS) for p in PROJECTS.values()):
    raise RuntimeError("Duplicate Lean statement IDs")


# Pinned Lean 4.36.0, one isolated "grind" per task. Keep classifications
# stable across builds and check again when changing a statement or toolchain.
PRACTICE=frozenset("""
    CR03 CR12 ES01 ES02 ES04 ES08 ES12 ES13 ES17 ES18 ES19 ES20 ES21 ES24 ED01
""".split())
if not PRACTICE <= TASKS.keys():
    raise RuntimeError("Unknown practice statement")


def source(key,proof):
    return BY_KEY[key].source(key,proof)

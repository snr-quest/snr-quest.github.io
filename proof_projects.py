"""Trusted routing by fixed theorem ID. Submitted records cannot select Lean code."""
import mw_tasks
import crb_tasks
import es_tasks

PROJECTS = {p.PROJECT:p for p in (mw_tasks,crb_tasks,es_tasks)}
BY_KEY = {key:p for p in PROJECTS.values() for key in p.TASKS}
TASKS = {key:p.TASKS[key] for key,p in BY_KEY.items()}
if len(TASKS) != sum(len(p.TASKS) for p in PROJECTS.values()):
    raise RuntimeError("Duplicate Lean statement IDs")


def source(key,proof):
    return BY_KEY[key].source(key,proof)

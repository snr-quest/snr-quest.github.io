"""L-FL-002-Near-Field-CRB. Independent fixed goals. See CRB.md for the modelling assumptions."""
from pathlib import Path

PROJECT = "crb-v1"
MANIFEST = "crb.json"
DEFS = "Estimation.lean"
PAGE = "crb.html"
JOIN = "crb.txt"
TITLE = "Near-Field Localization and Cramér–Rao Bounds"
NAMESPACE = "Estimation"
BASE = (Path(__file__).parent/"formal"/"WirelessMathlib"/"Estimation.lean").read_text(encoding="utf8").rstrip()
GROUPS = [
    ["相位的一阶变化","Phase variations"],
    ["联合 Fisher 信息","Joint Fisher information"],
    ["可辨识性与误差","Identifiability and error"],
    ["排序保证","Ranking guarantees"],
]
TASKS = {}


def task(group, level, zh, en, hint_zh, hint_en, statement, related=()):
    key = f"CR{len(TASKS)+1:02d}"
    TASKS[key] = dict(id=key,group=group,level=level,title=[zh,en],
                      hint=[hint_zh,hint_en],related=[f"CR{i:02d}" for i in related],
                      statement="theorem "+key+" "+statement.strip()+" := by")


task(0,1,"二阶相位的角度导数","Angular variation",
     "给定 sin θ 和 cos θ 的一阶变化为 c 和 −s，固定 h = 1/(2R)。",
     "Supply c and −s as the variations of sin θ and cos θ. Hold h = 1/(2R) fixed.",
     """(x s c h : Rat) :
    (phase x ⟨s,c⟩ ⟨c,-s⟩ ⟨h,0⟩).slope = x*c + 2*x*x*s*c*h""")
task(0,1,"二阶相位的距离导数","Range variation",
     "距离变化时，h 的一阶变化为 −2h²。相位已除去波数。",
     "Use −2h² for the variation of h with range. Phase is divided by the wavenumber.",
     """(x s c h : Rat) :
    (phase x ⟨s,0⟩ ⟨c,0⟩ ⟨h,-2*h*h⟩).slope = 2*x*x*c*c*h*h""",[1])
task(0,2,"球面波距离导数的稳定形式","Rationalize the range variation",
     "设 d 为斜距，z = R − x sin θ，y = x cos θ。用平方差消去两个接近的数之差。",
     "Let d be path length, z = R − x sin θ and y = x cos θ. Avoid subtracting nearly equal terms.",
     """(d z y : Rat) (hd : d ≠ 0) (hp : d+z ≠ 0)
    (hg : d*d = z*z+y*y) :
    1-z/d = y*y/(d*(d+z))""",[2])

task(1,1,"加入一个传感器","Add a sensor",
     "证明角度信息的增量等于新传感器角度导数的平方。s、t、u 是位置的二、三、四次幂之和。",
     "Update the second through fourth moments s, t and u. The new angular contribution is a square.",
     """(p g s t u x : Rat) :
    aa p g (s+x*x) (t+x*x*x) (u+x*x*x*x) =
      aa p g s t u + (p*x+g*x*x)*(p*x+g*x*x)""",[1])
task(1,1,"交叉项与距离信息","Cross and range updates",
     "对同一坐标的两列导数做外积。公共尺度已约去。",
     "Use the outer product of the two variations at one coordinate. The scale is suppressed.",
     """(p g b t u x : Rat) :
    ar p g b (t+x*x*x) (u+x*x*x*x) = ar p g b t u + (p*x+g*x*x)*(b*x*x) ∧
    rr b (u+x*x*x*x) = rr b u + (b*x*x)*(b*x*x)""",[2,4])
task(1,2,"消去二次项系数","Eliminate the quadratic term",
     "把归一化 Fisher 矩阵的行列式化为位置矩构成的乘积。无需假设可逆。",
     "Factor the normalized Fisher determinant using coordinate moments. Invertibility is unnecessary.",
     """(p g b s t u : Rat) :
    gram (aa p g s t u) (ar p g b t u) (rr b u) =
      b*b*p*p*(s*u-t*t)""",[4,5])
task(1,3,"逆矩阵首列与角度下界","Recover the angle bound",
     "已知逆矩阵首列为 (v,w)。联立两式消元，保留非奇异条件，说明为何二阶模型的角度项与距离无关。",
     "Eliminate w from the inverse column equations. Preserve nonsingularity to justify range cancellation.",
     """(p g b s t u v w : Rat)
    (h1 : aa p g s t u*v + ar p g b t u*w = 1)
    (h2 : ar p g b t u*v + rr b u*w = 0)
    (hb : b ≠ 0) (hd : p*p*(s*u-t*t) ≠ 0) :
    v = u/(p*p*(s*u-t*t))""",[6])
task(2,1,"单个有效观测的退化","Detect rank one",
     "原点的相位导数为零。另一个传感器无论位置如何，只贡献一个秩至多为一的外积。",
     "The origin contributes zero. The remaining sensor contributes one outer product.",
     """(x y : Rat) : gram (x*x) (x*y) (y*y) = 0""",[6])
task(2,2,"可辨识的最小几何条件","A minimal identifiable array",
     "对位置 0、x、y，证明两个非零坐标不同时，位置矩行列式非零。",
     "For sites 0, x and y, factor the moment determinant and use the distinct nonzero coordinates.",
     """(x y : Rat) (hx : x ≠ 0) (hy : y ≠ 0) (hd : x-y ≠ 0) :
    gram (x*x+y*y) (x*x*x+y*y*y) (x*x*x*x+y*y*y*y) ≠ 0""",[8])
task(2,2,"信息矩阵的扰动项","Account for matrix errors",
     "三个矩阵元素分别偏移 x、y、z。保留全部二次误差，避免把线性近似当成等式。",
     "Perturb the three entries by x, y and z. Retain all quadratic errors.",
     """(a c b x y z : Rat) :
    gram (a+x) (c+y) (b+z) - gram a c b =
      a*z + b*x - 2*c*y + gram x y z""",[6])
task(3,3,"有效信息的误差恒等式","Efficient information error",
     "两模型的行列式分别为 g₁ 和 g₂，距离信息非零。通分给出有效角度信息的误差。",
     "Use nonzero range information to clear denominators in the difference of two Schur complements.",
     """(a c b x y z : Rat) (hb : b ≠ 0) (hz : z ≠ 0) :
    (info a c b - info x y z)*(b*z) =
      gram a c b*z - gram x y z*b""",[10])
task(3,2,"排序不变的充分条件","Protect the ordering",
     "二阶模型给出信息 a、b，另一模型给出 x、y。若单侧误差之和小于原差距，证明 A 仍有更多信息。",
     "If the original information gap a−b exceeds the combined one-sided errors, prove that A still wins.",
     """(a b x y e f : Rat) (hx : a-x ≤ e) (hy : y-b ≤ f)
    (h : e+f < a-b) : y < x""",[11])


def source(key,proof):
    indented="\n".join("  "+line for line in proof.splitlines())
    return (BASE+"\n\nnamespace Estimation\n\n"+TASKS[key]["statement"]+"\n"+indented+
            "\n\n#print axioms Estimation."+key+"\nend Estimation\n")

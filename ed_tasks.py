"""L-FL-005-Conjecture-Prerequisite-Lemmas. Scored Std prerequisite lemmas extracted from L-CD-004-RF-Chain-Gap and L-CD-005-Sampling-Phase-Transition."""
from pathlib import Path

PROJECT = "cd-v1"
MANIFEST = "edges.json"
DEFS = "ConjectureEdges.lean"
PAGE = "edges.html"
JOIN = "edges.txt"
TITLE = "L-CD-004-RF-Chain-Gap & L-CD-005-Sampling-Phase-Transition · Prerequisite Lemmas"
NAMESPACE = "EdgesStd"
BASE = (Path(__file__).parent / "formal" / "WirelessMathlib" / DEFS).read_text(encoding="utf8").rstrip()
GROUPS = [
    ["L-CD-004-RF-Chain-Gap · 柯西核分离与秩一消元", "L-CD-004-RF-Chain-Gap · Cauchy kernel separation"],
    ["L-CD-004-RF-Chain-Gap · 加权谱下界与 Schur 补", "L-CD-004-RF-Chain-Gap · Weighted spectral lower bounds"],
    ["L-CD-005-Sampling-Phase-Transition · 线性重构上界与同码下界", "L-CD-005-Sampling-Phase-Transition · Linear recovery & zero-cell bounds"],
    ["L-CD-005-Sampling-Phase-Transition · 木板覆盖与任意阈值转移", "L-CD-005-Sampling-Phase-Transition · Plank avoidance & threshold transfer"],
]
TASKS = {}


def task(group, level, zh, en, hz, he, statement, related=()):
    key = f"ED{len(TASKS)+1:02d}"
    TASKS[key] = dict(id=key, group=group, level=level, title=[zh, en],
                      hint=[hz, he], related=[f"ED{i:02d}" for i in related],
                      statement="theorem " + key + " " + statement.strip() + " := by")


task(0, 1, "单步柯西核分离", "One-step Cauchy kernel separation",
     "通分后消去正分母，验证左端余项等于两个 Cayley 因子的乘积再乘 1/(x+y)。",
     "Clear positive denominators and verify the residual equals the product of the two Cayley factors times 1/(x+y).",
     """(x y s : Rat) (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) :
    1 / (x + y) - 2 * s / ((x + s) * (y + s)) =
      ((x - s) / (x + s)) * ((y - s) / (y + s)) * (1 / (x + y))""")
task(0, 1, "单因子收缩界", "Single-factor taper bound",
     "展开 absR 并分 x ≥ t 与 x < t 两种情况；由于 x > 0 且 t > 0，分子严格小于分母 x + t。",
     "Unfold absR and split on x ≥ t vs x < t; positivity of x and t keeps |x - t| < x + t.",
     """(x t : Rat) (hx : 0 < x) (ht : 0 < t) :
    absR ((x - t) / (x + t)) < 1""")
task(0, 2, "有限乘积衰减界", "Finite product taper bound",
     "对移位列表 s 做归纳，结合单因子收缩界与乘积绝对值控制证明 |taperR s x| ≤ 1。",
     "Induct on the shift list s and combine ED02 with multiplicative bounds on absR.",
     """(s : List Rat) (x : Rat) (hx : 0 < x) (hs : allPos s) :
    absR (taperR s x) ≤ 1""", [2])
task(0, 3, "多移位秩一分离展开", "Multi-shift rank-one Cauchy separation",
     "对正列表 s 做归纳，每次把新移位 t 放到列表首项构造一对长度为 s.length 的因子函数列表。",
     "Induct on the positive shift list s, prepending one rank-one factor pair using ED01 at each step.",
     """(s : List Rat) (hs : allPos s) :
    ∃ fs gs : List (Rat → Rat),
      fs.length = s.length ∧ gs.length = s.length ∧
      ∀ x y : Rat, 0 < x → 0 < y →
        1 / (x + y) - evalZip fs gs x y = taperR s x * taperR s y * (1 / (x + y))""", [1])

task(1, 1, "2×2 对称 Schur 补正定性", "Symmetric 2×2 Schur positivity",
     "由 absR o < d 推出 d² > o²，利用 schur2 的定义证明行列式严格为正。",
     "Deduce o*o < d*d from absR o < d to show schur2 d o > 0.",
     """(d o : Rat) (hd : 0 < d) (hdom : absR o < d) :
    0 < schur2 d o""")
task(1, 2, "特征值下界与未覆盖权重", "Eigenvalue floor on uncovered weight",
     "对 coverBound 匹配的列表递归归纳，利用 a ≤ e、c ≤ 1 与 0 ≤ a 逐项放缩。",
     "Induct along coverBound ev cov, applying a ≤ e, c ≤ 1, and 0 ≤ a termwise.",
     """(ev cov : List Rat) (a : Rat) (ha : 0 ≤ a) (hc : coverBound a ev cov) :
    a * (countR ev - sumR cov) ≤ sumZip (fun e c => e * (1 - c)) ev cov""")
task(1, 2, "非负加权误差上界", "Weighted sum upper bound",
     "按长度相等同步归纳 w 和 loss，用 0 ≤ u 与 v ≤ e 控制每项乘积。",
     "Induct on w and loss with equal length, bounding each term u*v ≤ e*u.",
     """(w loss : List Rat) (e : Rat) (hlen : w.length = loss.length)
    (hw : allNonneg w) (hl : allLe e loss) :
    sumZip (fun u v => u * v) w loss ≤ e * sumR w""")
task(1, 3, "加权谱维数下界检验", "Weighted spectral dimension lower bound",
     "把特征值下界与加权平均上界通过迹恒等式相连，与 gap 比较得出至少一项严格超出 e。",
     "Chain ED06 and ED07 through trace_eq to contradict hgap when all losses stay at most e.",
     """(w loss ev cov : List Rat) (a k e : Rat)
    (hlen : w.length = loss.length) (hw : allNonneg w) (ha : 0 ≤ a)
    (hc : coverBound a ev cov) (hcap : sumR cov ≤ k)
    (htr : sumZip (fun u v => u * v) w loss = sumZip (fun u v => u * (1 - v)) ev cov)
    (hgap : e * sumR w < a * (countR ev - k)) :
    ¬ allLe e loss""", [6, 7])

task(2, 1, "同观测双输入碰撞下界", "Two-input collision lower bound",
     "把 data f = data g 代入，再用三角不等式连接 target f、dec (data f) 与 target g。",
     "Substitute data f = data g and combine both decoder error bounds via the triangle inequality.",
     """{X Y : Type} (data : X → Y) (target : X → Rat) (f g : X)
    (hs : data f = data g) (dec : Y → Rat) (e : Rat)
    (hf : absR (target f - dec (data f)) ≤ e)
    (hg : absR (target g - dec (data g)) ≤ e) :
    absR (target f - target g) ≤ 2 * e""")
task(2, 2, "离散 Cauchy–Schwarz 不等式", "Discrete Cauchy–Schwarz inequality",
     "对向量 u、v 归纳或构造二次非负判别式 sumZip (fun x y => sqR (a*x - b*y)) ≥ 0。",
     "Induct on equal-length lists u, v using the square identity (u_i v_j - v_i u_j)^2 ≥ 0 or quadratic nonnegativity.",
     """(u v : List Rat) (hlen : u.length = v.length) :
    sqR (dotR u v) ≤ l2sqR u * l2sqR v""")
task(2, 2, "量化误差 L1 放大上界", "L1 quantization noise amplification",
     "按 c 与 err 等长同步归纳，对每项应用 |c_i * err_i| ≤ |c_i| * e 并汇总。",
     "Induct on equal-length lists c and err, bounding each |c_i * err_i| by e * |c_i|.",
     """(c err : List Rat) (e : Rat) (hlen : c.length = err.length)
    (he : 0 ≤ e) (hb : boundedBy e err) :
    absR (dotR c err) ≤ e * l1R c""")
task(2, 3, "开零元盒到闭对偶界", "Open zero-cell to closed dual bound",
     "若 cap < |target v|，取 r = (cap + |target v|) / (2 * |target v|) < 1，在 ±r•v 上触发 ED09 同码矛盾。",
     "If cap < absR (target v), set r = (cap + absR (target v)) / (2 * absR (target v)) < 1 and contradict ED09 on ±(smul r v).",
     """{H Y : Type} (smul : Rat → H → H) (neg : H → H)
    (target : H → Rat) (meas : Nat → H → Rat) (m : Nat)
    (data : H → Y) (dec : Y → Rat) (y : Y) (v : H) (e cap : Rat)
    (he : 0 < e) (hcap : 0 ≤ cap)
    (hlin : ∀ r : Rat, target (smul r v) = r * target v)
    (hneg : ∀ r : Rat, target (neg (smul r v)) = -(r * target v))
    (hmeas : ∀ r : Rat, ∀ i, i < m → meas i (smul r v) = r * meas i v)
    (hmneg : ∀ r : Rat, ∀ i, i < m → meas i (neg (smul r v)) = -(r * meas i v))
    (hbox : ∀ i, i < m → absR (meas i v) ≤ e)
    (hzero : ∀ f : H, (∀ i, i < m → absR (meas i f) < e) → data f = y)
    (hunif : ∀ r : Rat, 0 < r → r < 1 →
      absR (target (smul r v) - dec (data (smul r v))) ≤ cap ∧
      absR (target (neg (smul r v)) - dec (data (neg (smul r v)))) ≤ cap) :
    absR (target v) ≤ cap""", [9])

task(3, 1, "单次变号的木板安全边距", "Single sign-flip plank margin",
     "化简 hopt 得到 sqR s ≤ s * (ip - t)，再用 |s| = r > 0 与 r ≤ absR (ip - t) 完成消元。",
     "Simplify hopt to sqR s ≤ s * (ip - t) and divide by r = absR s > 0.",
     """(zsq cost ip t r s : Rat) (hr : 0 < r) (hs : absR s = r)
    (hopt : (zsq - 4 * s * ip + 4 * sqR s) - 2 * (cost - 2 * s * t) ≤ zsq - 2 * cost) :
    r ≤ absR (ip - t)""")
task(3, 2, "任意阈值下的木板余量预算", "Plank room budget for arbitrary thresholds",
     "把 k * (e / (1 + k * e)) + p 中的 p 替换为 1 / (1 + k * e)，由 1 + k * e > 0 化简为 1。",
     "Bound p by 1 / (1 + k * e) and combine fractions over the positive denominator 1 + k * e.",
     """(k e p : Rat) (hk : 0 ≤ k) (he : 0 < e) (hp : p ≤ 1 / (1 + k * e)) :
    k * (e / (1 + k * e)) + p ≤ 1""")
task(3, 2, "双侧偏移不越过任一阈值", "Shifted pair stays on the same side of a threshold",
     "分 uz ≥ t 与 uz < t 两种情况展开 absR (uz - t) 与 absR pv < r，证明 uz ± pv 严格在同一侧。",
     "Split on uz ≥ t vs uz < t using absR pv < r ≤ absR (uz - t) to keep uz ± pv strictly on the same side.",
     """(uz pv t r : Rat) (hm : r ≤ absR (uz - t)) (hs : absR pv < r) :
    (uz + pv < t ∧ uz - pv < t) ∨ (t < uz + pv ∧ t < uz - pv)""")
task(3, 3, "任意固定阈值的对偶代价转移", "Threshold-transfer dual bound",
     "若 (1 + k*e) * cap < absR (target v)，取中间比例 p ∈ (cap / |target v|, 1 / (1 + k*e))，用 ED14、ED15 与 ED09 导出矛盾。",
     "If (1 + k*e) * cap < absR (target v), pick p strictly between cap / absR (target v) and 1 / (1 + k*e) and combine ED14, ED15, and ED09.",
     """{H Y : Type} (add sub : H → H → H) (smul : Rat → H → H)
    (target : H → Rat) (meas : Nat → H → Rat) (thresh : Nat → Rat) (m : Nat)
    (data : H → Y) (dec : Y → Rat) (z v : H) (k e cap : Rat)
    (hk : 0 ≤ k) (he : 0 < e) (hcap : 0 ≤ cap)
    (hmargin : ∀ j, j < m → e / (1 + k * e) ≤ absR (meas j z - thresh j))
    (hbox : ∀ j, j < m → absR (meas j v) ≤ e)
    (htadd : ∀ p : Rat, target (add z (smul p v)) = target z + p * target v)
    (htsub : ∀ p : Rat, target (sub z (smul p v)) = target z - p * target v)
    (hmadd : ∀ p : Rat, ∀ j, j < m → meas j (add z (smul p v)) = meas j z + p * meas j v)
    (hmsub : ∀ p : Rat, ∀ j, j < m → meas j (sub z (smul p v)) = meas j z - p * meas j v)
    (hstab : ∀ f g : H,
      (∀ j, j < m → (meas j f < thresh j ∧ meas j g < thresh j) ∨ (thresh j < meas j f ∧ thresh j < meas j g)) →
      data f = data g)
    (hunif : ∀ p : Rat, 0 < p → k * (e / (1 + k * e)) + p ≤ 1 →
      absR (target (add z (smul p v)) - dec (data (add z (smul p v)))) ≤ cap ∧
      absR (target (sub z (smul p v)) - dec (data (sub z (smul p v)))) ≤ cap) :
    absR (target v) ≤ (1 + k * e) * cap""", [9, 14, 15])


def source(key, proof):
    indented = "\n".join("  " + line for line in proof.splitlines())
    return (BASE + "\n\nnamespace EdgesStd\n\n" + TASKS[key]["statement"] + "\n" + indented +
            "\n\n#print axioms EdgesStd." + key + "\nend EdgesStd\n")

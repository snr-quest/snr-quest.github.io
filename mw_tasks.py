"""Fixed statements for the first Formalization Lab project. No submitted declarations."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROJECT = "mw-v1"
NAMESPACE = "Microwave"
MANIFEST = "project.json"
DEFS = "Network.lean"
PAGE = "index.html"
JOIN = "join.txt"
TITLE = "General Microwave Networks with Reflections"
VERSION = "4.36.0"
BASE = (ROOT / "formal" / "Network.lean").read_text(encoding="utf8").rstrip()
GROUPS = [
    ["端口与回波","Ports and feedback"],
    ["标量级联","Scalar cascades"],
    ["网络守恒律","Network laws"],
    ["双模反馈","Two-mode feedback"],
]
TASKS = {}


def task(group, level, zh, en, hint_zh, hint_en, statement, related=()):
    key = f"MW{len(TASKS)+1:02d}"
    TASKS[key] = dict(id=key, group=group, level=level, title=[zh,en],
                      hint=[hint_zh,hint_en], related=[f"MW{i:02d}" for i in related],
                      statement="theorem "+key+" "+statement.strip()+" := by")


PORTS = "(q : Ports L M) (s : Ports M R) (x : L) (z : R)"
PAIR = PORTS+" (w v : M)\n    (h : Coupled q s x z w v)"
SCALAR = "(q s : S) (w v : Rat)\n    (h : Coupled (waves q) (waves s) 1 0 w v)"
BUDGET = PAIR+"\n    (p : L → Rat) (m : M → Rat) (u : R → Rat)"
DUAL = "(k : Mat) (u w : Vec) (h : feedback k u w)"

task(0,1,"消去反向波","Eliminate the return wave",
     "从连接的两个等式消去 v。","Eliminate v using the two connection equations.",
     PAIR+" :\n    w = RoundTrip q s x z w")
task(0,1,"由不动点恢复连接","Recover a connection",
     "把后级返回的波代入连接条件。","Use the return from the second network as the backward wave.",
     PORTS+" (w : M)\n    (h : w = RoundTrip q s x z w) :\n    Coupled q s x z w (s.left w z)",[1])
task(0,1,"隔离反向输入","Ignore an isolated return",
     "前级输出与返回波无关。证明任意参考值都给出相同输出。","The first output ignores its return input. Compare with any reference wave.",
     PAIR+" (v0 : M)\n    (hi : ∀ a b, q.right x a = q.right x b) :\n    s.right w z = s.right (q.right x v0) z",[1])
task(0,2,"输出的存在条件","Characterize output existence",
     "双向证明。将内部两条波方程与单个不动点联系起来。","Prove both directions between two internal wave equations and one fixed point.",
     PORTS+" (y : R) :\n    Transmits q s x z y ↔ ∃ w, w = RoundTrip q s x z w ∧ y = s.right w z",[1,2])

task(1,1,"提取环路分母","Recover the loop denominator",
     "展开标量波的定义，整理成无除法等式。","Expand the scalar port equations and collect terms without division.",
     SCALAR+" :\n    det q s * w = q.rl",[1])
task(1,2,"恢复完整传输系数","Recover the full transmission",
     "使用非零分母条件，从连接方程推导含反射的传输。","Use the nonzero denominator to recover the transmission including reflections.",
     SCALAR+" (hd : det q s ≠ 0) :\n    (waves s).right w 0 = direct q s / det q s",[5])
task(1,1,"单侧匹配即可","One matched interface suffices",
     "只需相邻的一个反射系数为零。","Use either facing reflection coefficient being zero.",
     SCALAR+" (hz : q.rr = 0 ∨ s.ll = 0) :\n    (waves s).right w 0 = direct q s",[5])
task(1,2,"奇异环路无稳态","Rule out a singular steady state",
     "说明分母为零且激励非零时，内波方程没有解。","Show why a zero denominator with nonzero excitation precludes any solution.",
     "(q s : S) (hd : det q s = 0) (hn : q.rl ≠ 0) :\n    ¬ ∃ w v, Coupled (waves q) (waves s) 1 0 w v",[5])
task(1,1,"回波迭代的残差","Propagate a residual",
     "执行一次往返更新，比较前后残差。","Track how one round trip changes the residual.",
     "(a k w : Rat) :\n    residual a k (a + k*w) = k * residual a k w")
task(1,2,"截断误差的精确证书","Certify truncation error",
     "用已知残差写出迭代值和精确解的差。","Express the exact error of an iterate using its measured residual.",
     "(a k w t : Rat) (ht : t = a + k*t) (hk : 1-k ≠ 0) :\n    t-w = residual a k w / (1-k)",[9])

task(2,1,"无损意味着无源","Losslessness implies passivity",
     "对任意入射波，把能量等式放宽为不等式。","Relax the power identity for arbitrary incident waves.",
     "(q : Ports L R) (p : L → Rat) (u : R → Rat)\n    (hq : Lossless q p u) : Passive q p u")
task(2,2,"级联时内部功率相消","Cancel internal power",
     "分别在两侧使用守恒律，消去同一参考面上的两项。","Apply each conservation law at the same interface and cancel both internal powers.",
     BUDGET+"\n    (hq : Lossless q p m) (hs : Lossless s m u) :\n    p (q.left x v) + u (s.right w z) = p x + u z",[11])
task(2,2,"级联不能产生额外功率","Compose passive networks",
     "保留双向波，只对已经存在的连接解比较功率。","Keep both waves. Compare power on a feasible connected state.",
     BUDGET+"\n    (hq : Passive q p m) (hs : Passive s m u) :\n    p (q.left x v) + u (s.right w z) ≤ p x + u z",[12])
task(2,3,"内部回波与互易性","Preserve reciprocity with returns",
     "对两个激励分别写出界面波。中间配对项应逐项抵消。","Use the two excitations and eliminate both internal pairing terms.",
     PAIR+"""
    (a : L) (b : R) (c d : M) (h2 : Coupled q s a b c d)
    (p : L → L → Rat) (m : M → M → Rat) (u : R → R → Rat)
    (hq : Reciprocal q p m) (hs : Reciprocal s m u) :
    p x (q.left a d) + u z (s.right c b) =
      p a (q.left x v) + u b (s.right w z)""",[12,13])

task(3,1,"无耦合时的第一模式","Decouple the first mode",
     "第一行的非对角项为零时，保留本地回波。","Keep the local return when the first off-diagonal coefficient vanishes.",
     DUAL+" (hb : k.b = 0) :\n    (1-k.a)*w.1 = u.1",[5])
task(3,2,"消去第二模式","Eliminate the second mode",
     "无需假设可逆。用两个分量方程消去第二个未知量。","Eliminate the second unknown without assuming invertibility.",
     DUAL+" :\n    minor k * w.1 = (1-k.d)*u.1 + k.b*u.2",[15])
task(3,2,"构造双模稳态解","Construct a two-mode solution",
     "用给定的逆矩阵候选，证明满足两个分量方程。","Substitute the proposed inverse into both wave equations.",
     """(k : Mat) (u : Vec) (hd : minor k ≠ 0) :
    feedback k u (((1-k.d)*u.1 + k.b*u.2) / minor k,
                  (k.c*u.1 + (1-k.a)*u.2) / minor k)""",[16])
task(3,3,"双模稳态唯一性","Prove uniqueness of two-mode waves",
     "比较两解之差，保留非奇异条件。","Compare the two solutions, keeping the nonsingularity condition.",
     DUAL+" (v : Vec)\n    (hv : feedback k u v) (hd : minor k ≠ 0) : w = v",[16,17])


def source(key,proof):
    """A standalone file with the exact trusted statement and a single proof hole."""
    indented="\n".join("  "+line for line in proof.splitlines())
    return (BASE+"\n\nnamespace Microwave\nvariable {L M R : Type}\n\n"+
            TASKS[key]["statement"]+"\n"+indented+
            "\n\n#print axioms Microwave."+key+"\nend Microwave\n")

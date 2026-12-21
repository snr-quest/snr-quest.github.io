"""FL-003. Agent statements use Std. The trusted real-valued proof is separate."""
from pathlib import Path

PROJECT, NAMESPACE = "es-v1", "Sensing"
PAGE, MANIFEST, JOIN = "sensing.html","sensing.json","sensing.txt"
TITLE = "Error Sensing · Finite samples and recovery"
DEFS = "ErrorSensing.lean"
BASE = (Path(__file__).parent/"formal"/"WirelessMathlib"/DEFS).read_text(encoding="utf8").rstrip()
GROUPS = [
    ["假设与量程","Hypotheses and range"],
    ["区间均值与消去","Cell means and cancellation"],
    ["有限观测与量化","Finite data and quantization"],
    ["重建误差下界","Recovery lower bounds"],
]
TASKS = {}


def task(level,zh,en,hz,he,statement,related=()):
    key=f"ES{len(TASKS)+1:02d}"
    TASKS[key]=dict(id=key,level=level,group=len(TASKS)//4,title=[zh,en],hint=[hz,he],
                    statement="theorem "+key+" "+statement+" := by",
                    related=[f"ES{i:02d}" for i in related])


task(1,"采样中心对齐","Align sampling centers",
     "采样间隔是单元长度的 16 倍。把等式代入采样时刻。","Substitute the spacing at a sample time.",
     "(t h m : Rat) (ht : t = 16*h) : m*t = (16*m)*h")
task(1,"频带远离零点","Exclude zero frequency",
     "半带宽小于中心频率。证明频带下端严格为正。","The half width is smaller than the center.",
     "(u d : Rat) (hd : d < u) : 0 < u-d")
task(2,"截断窗口内的指标","Bound the two indices",
     "积化和差得到 31±m。验证两个指标都在 1 到 61 内。","Use the window to bound both product-to-sum indices.",
     "(m : Int) (hm : inside m) : 1 ≤ 31-m ∧ 31-m < 62 ∧ 1 ≤ 31+m ∧ 31+m < 62")
task(2,"量程与量化误差","Transfer the range budget",
     "e 为最大误差，k 为量化级数，r 为半量程。保留连续残差预算约束。",
     "Transfer the continuous range budget to k times the maximum error e.",
     "(e k r h w : Rat) (he : e*k ≤ r) (hr : 2*r ≤ h*w) : 2*e*k ≤ h*w")
task(1,"中心投影残差","Subtract the centered mean",
     "s 是单频区间平均乘子。把差改写为乘积。","Factor the single-frequency error using the mean multiplier s.",
     "(s a : Rat) : error a (s*a) = center s*a")
task(1,"非零频谱因子","Cancel a nonzero factor",
     "在频带上 q 非零。可用 Rat.div_mul_cancel。","Keep q nonzero. Rat.div_mul_cancel is available.",
     "(c q : Rat) (hq : q ≠ 0) : weight c q * q = c",[2,5])
task(2,"消去互反权重","Cancel inverse weighting",
     "先建立单频抵消关系，再消去三角分量的公因子。","Combine the reciprocal and residual identities with amplitude a.",
     "(c s a : Rat) (hq : center s ≠ 0) : error (weight c (center s)*a) (s*(weight c (center s)*a)) = c*a",[5,6])
task(2,"镜像频带求和","Pair mirrored bands",
     "正负偏移时余弦项相同，正弦项相反。证明交叉项抵消。","Opposite frequency offsets reverse the odd cross-term.",
     "(s c x y : Rat) : (s*x+c*y)+(s*x-c*y) = 2*s*x",[7])
task(1,"叠加零观测信号","Add a null observation",
     "只在指定窗口使用零残差条件。","Use zero residual only at the given indices.",
     "(a g : Int → Rat) (hg : ∀ m, inside m → g m = 0) : same (fun m => a m+g m) (fun m => a m-g m)",[3])
task(1,"任意公共量化器","Any common quantizer",
     "不要求量化器线性或可逆。","The quantizer need not be linear or invertible.",
     "(a b : Int → Rat) (q : Rat → Int) (hs : same a b) : ∀ m, inside m → q (a m) = q (b m)",[9])
task(2,"观测向量相等","Equality of observation vectors",
     "readout 限制了定义域。用函数外延性和索引的范围证明。","Use function extensionality and the restricted index property.",
     "(a b : Int → Rat) (hs : same a b) : readout a = readout b",[9])
task(2,"窗口外的反证","Distinguish outside the window",
     "在 m = 31 处使用函数相等的推论。","Use evaluation of a function equality at m = 31.",
     "(a b : Int → Rat) (h : a 31 ≠ b 31) : a ≠ b",[11])
task(1,"单个共同重建值","One common output",
     "将完全相同的数据送入同一个解码器。","Apply the same decoder to equal data.",
     "(a b : Int → Rat) (f : (Int → Rat) → Rat) (h : a = b) : f a = f b",[10])
task(2,"两点误差恒等式","Two-error identity",
     "将两个平方误差展开，保留公共偏差项。","Expand both squares while retaining the common bias.",
     "(f g z : Rat) : sq (z-(f+g)) + sq (z-(f-g)) = 2*sq (z-f) + 2*sq g",[13])
task(2,"共同球交集为空","Disjoint recovery balls",
     "两个半径 r 的误差区间若相交，中心间距至多 2r。","Two radius-r intervals with a shared point have separation at most 2r.",
     "(a b r : Rat) (h : 2*r < a-b) : ¬ fit a b r",[13])
task(3,"否定统一恢复保证","Rule out a uniform decoder",
     "两个可行误差平方和与半距离下界矛盾。解码器的定义域只含窗口内的数据。",
     "Show that the joint error budget contradicts the lower bound. The decoder sees only the restricted vector.",
     """(a b : Int → Rat) (f : ({i : Int // inside i} → Rat) → Rat)
    (x y : Rat → Rat) (r : Rat) (hs : same a b)
    (h : ∀ z, 2*r < x z + y z) :
    ¬ (x (f (readout a)) ≤ r ∧ y (f (readout b)) ≤ r)""",[11,14,15])


def source(key,proof):
    body="\n".join("  "+line for line in proof.splitlines())
    return BASE+"\n\nnamespace Sensing\n\n"+TASKS[key]["statement"]+"\n"+body+"\n\n#print axioms Sensing."+key+"\nend Sensing\n"

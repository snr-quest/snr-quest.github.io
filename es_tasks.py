"""L-FL-003-Error-Sensing-Obstruction. Agent statements use Std. The trusted real-valued proof is separate."""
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
    ["信号空间与频谱","Signal space and spectrum"],
    ["连续投影与量化","Projection and quantization"],
    ["原文误差界与量词","The bound and its quantifiers"],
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


task(1,"角频率换元","Convert angular frequencies",
     "k 是频率换算常数，m 和 a 是中心频率及半带宽。实数证明取 k = 2π。",
     "Expand the rescaled center and offset. In the analytic proof k equals 2π.",
     "(k m a r : Rat) : k*(m+a*r) = k*m+(k*a)*r",[2])
task(2,"频带坐标的逆映射","Invert the band coordinate",
     "用非零半带宽 a 消去缩放。可用 Rat.mul_div_cancel。",
     "Commute the factors and apply Rat.mul_div_cancel with the nonzero half width.",
     "(m a r : Rat) (ha : a ≠ 0) : ((m+a*r)-m)/a = r",[17])
task(1,"共轭镜像合成","Pair conjugate bands",
     "把复数写成实部和虚部。验证对称频带相加只留下两倍实部。",
     "Represent a complex number by its two components and add its conjugate.",
     "(x y : Rat) : x+x = 2*x ∧ y+(-y) = 0",[8,17])
task(2,"从频带到带外为零","Exclude every out-of-band point",
     "在频谱代表元相等的点上推理。f 是变换值，s 是显式频谱。保留直流空带。",
     "Work at a point of agreement between transform f and spectrum s. Retain the gap around zero.",
     "(w l u f s : Rat) (he : f = s) (hs : s ≠ 0 → l ≤ w ∧ w ≤ u) (h : w < l ∨ u < w) : f = 0",[2,19])

task(1,"左闭右开的投影单元","Half-open projection cells",
     "x 是 t/h。注意远端不等式是严格的。",
     "Use x = t/h. The right endpoint is excluded.",
     "(x n : Rat) (hl : n ≤ x+1/2) (hu : x+1/2 < n+1) : n-1/2 ≤ x ∧ x < n+1/2",[1])
task(2,"同一单元内的距离","Distance within one cell",
     "x 和 y 均在以 c 为中心的单元内。证明距离不超过单元长度。",
     "Both arguments are in the cell centered at c. Bound their distance by the cell width.",
     "(x y c h : Rat) (hx : close x c h) (hy : close y c h) : close x y (2*h)",[21])
task(2,"量化箱中点误差","Midpoint error in one bin",
     "w 为半箱宽。闭区间允许最后一箱包含量程上端点。",
     "Use half-width w. Include the saturated endpoint of the last bin.",
     "(x a w : Rat) (hl : a ≤ x) (hu : x ≤ a+2*w) : close (a+w) x w",[4,21])
task(2,"九位量化误差预算","Nine-bit error budget",
     "e 是绝对误差，r 是量程半宽。先系数放大，再应用半量程公式。",
     "Scale the error e and substitute the common half-range r to recover the 9-bit bound.",
     "(e r h w p : Rat) (he : 512*e ≤ r) (hr : 2*r = h*w*p) : 1024*e ≤ h*w*p",[4,23])

task(2,"分母平方恒等式","Squared denominator identity",
     "s 代表 sinc 值，q = 1−s。把原文根号内的表达式化为 q 的二次式。",
     "Write the expression under the radical using q = 1−s, with s the sinc value.",
     "(s : Rat) : 1-sq s = center s*(2-center s)",[5])
task(2,"下确界的见证点","A witness for the infimum",
     "g 是候选下界，v 为频带边缘的已取到值。由两向不等式证明相等。",
     "g is a greatest lower bound and v is the attained band-edge value. Prove equality.",
     "(g v : Rat) (hi : g ≤ v) (hl : ∀ r : Rat, r ≤ v → r ≤ g) : g = v",[25])
task(1,"有限与无限数据的区别","Finite versus infinite data",
     "a 和 b 在窗口内相同，但在 31 处分离。保留两个量词域。",
     "The data agree on the restricted domain and separate at 31. Keep both domains explicit.",
     "(a b : Int → Rat) (hs : same a b) (ht : a 31 ≠ b 31) : readout a = readout b ∧ a ≠ b",[11,12])
task(3,"对每个解码器给出失败输入","A failing input for each decoder",
     "a 和 b 是两条输入的观测。x 和 y 表示对应误差。利用一次公共输出构造至少一个违反误差界的输入。",
     "x and y evaluate the losses for the two inputs. Use the common decoder output to select a failing input.",
     """(a b : Int → Rat) (x y : Rat → Rat) (r : Rat) (hs : same a b)
    (h : ∀ z, 2*r < x z + y z) :
    ∀ f : ({i : Int // inside i} → Rat) → Rat,
      r < x (f (readout a)) ∨ r < y (f (readout b))""",[16,24,26,27])

REFERENCES = {
    "SensingReference.lean": "sampling support finite_null factor_bounds cell_trig q_pos wave_cell diff_symm identical collision collision extra no_sample_decoder joint separation sample_obstruction",
    "SensingSpace.lean": "toAngular coord_inv synth spectrum_zero",
    "SensingQuantizer.lean": "cell_index no_clipping bin_error eq_six denom_eq exact_min",
    "SensingTheorem.lean": "infinite_data_separates two_inputs",
}
anchors = [(file,name) for file,names in REFERENCES.items() for name in names.split()]
if len(anchors) != len(TASKS):
    raise RuntimeError("Each ES statement needs a reference link")
for row,(file,name) in zip(TASKS.values(),anchors):
    row["reference"] = dict(file=file,theorem=name)


def source(key,proof):
    body="\n".join("  "+line for line in proof.splitlines())
    return BASE+"\n\nnamespace Sensing\n\n"+TASKS[key]["statement"]+"\n"+body+"\n\n#print axioms Sensing."+key+"\nend Sensing\n"

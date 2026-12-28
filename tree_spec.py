"""Reviewed as data. These are proposed research obligations, never proofs."""

import milac_spec
import isac_spec
import air_spec
import cd005_l4_spec

ROOTS = {
    "CD-004": "L-CD-004-RF-Chain-Gap",
    "CD-005": "L-CD-005-Sampling-Phase-Transition",
    milac_spec.CASE: milac_spec.PROJECT,
    isac_spec.CASE: isac_spec.PROJECT,
    air_spec.CASE: air_spec.PROJECT,
}

# A separate module keeps accepted proofs bound to their original source bytes.
SOURCE = "formal/ResearchTree.lean"
TREE_SOURCES = {"CD-004": SOURCE, "CD-005": SOURCE, milac_spec.CASE: milac_spec.SOURCE,
                isac_spec.CASE: isac_spec.SOURCE, air_spec.CASE: air_spec.SOURCE}
EXTRA_TREE_SOURCES = {"CD-005": (cd005_l4_spec.SOURCE,)}
TARGET_SOURCES = {tid: cd005_l4_spec.SOURCE for tid in cd005_l4_spec.TARGET_IDS}
NAMESPACES = {"CD-004": "RT4", "CD-005": "RT5", milac_spec.CASE: "RT8",
              isac_spec.CASE: "RT9", air_spec.CASE: "RT10"}

CONTEXT = {
    milac_spec.CASE: milac_spec.CONTEXT,
    isac_spec.CASE: isac_spec.CONTEXT,
    air_spec.CASE: air_spec.CONTEXT,
    "CD-004": (
        "固定前端覆盖两个闭扇区内的所有实方向，保持原损失上限 1/(2m)。L = ln(2m)，0 ≤ g(m) ≤ m，ln(1+g)/L → ν。记 c = 1/(2π²)，d = (2ν−ν²)/(2π²)。所有渐近预算均对每个 ε > 0、沿每条允许的序列最终成立。",
        "One fixed front end covers every real direction in the two closed sectors at loss ≤ 1/(2m). L = ln(2m), 0 ≤ g(m) ≤ m, ln(1+g)/L → ν. Write c = 1/(2π²), d = (2ν−ν²)/(2π²). Every asymptotic budget is eventual for each ε > 0 along each allowed sequence."),
    "CD-005": (
        "全树须共同找到 θ = (s₀,a,b)，满足 0.02650 < s₀ < 0.02651、a,b > 0、2.9 < b/a < 3.1。S = 2n+1，B ≥ 1，SB ≤ C，x = S/√C，h = (a+b)/2。左侧选 x < h，目标 r = a；右侧选 x ≥ h，目标 r = b。每个 ε > 0 先选 δ，再固定邻域内的单侧 s，最后取 C ≥ C₀(s)。比较原模型的最坏重构误差半径，严格保留并列最优。",
        "Find one shared θ = (s₀,a,b) with 0.02650 < s₀ < 0.02651, a,b > 0 and 2.9 < b/a < 3.1. S = 2n+1, B ≥ 1, SB ≤ C, x = S/√C, h = (a+b)/2. Left selects x < h with r = a, right selects x ≥ h with r = b. For each ε > 0 choose δ, fix a one-sided s in that neighborhood, then take C ≥ C₀(s). Compare the original worst-case decoding radii and include every tie."),
}


def node(key, target, title, claim, reduction, risk, refs=""):
    return dict(id=key, target=target, title=title, claim=claim, reduction=reduction,
                risk=risk, prerequisites=refs.split())


def split(key, children, join, assembly, hardest):
    return dict(parent=key, children=children.split(), join=join, assembly=assembly, hardest=hardest)


NODES = [
    node("CD-004", "LCD004_RFChainGap.Conjecture",
         ("分开两个扇区要多配几条射频链？", "What does separating two sectors cost?"),
         ("对每条允许的间隔序列，找到每个 m ≥ 1 的最小可行链数 K(m)，检验 (K−2m)/L² → c+d。",
          "For every allowed gap sequence, find the minimum feasible K(m) for each m ≥ 1 and test (K−2m)/L² → c+d."),
         ("把能设计出来的链数和任何设计都绕不过的下限分开。两者给出同一常数才有工程预算。",
          "Separate an achievable hardware budget from a limit on all front ends. Both must identify the same constant."),
         ("平均方向误差、有限 DFT 网格或数值拟合都可能漏掉闭区间内最差的方向。",
          "An average loss, a finite DFT grid or a fitted curve can miss the worst direction in a closed interval.")),
    node("CD-004-U", "RT4.Upper",
         ("构造可行前端", "Build an achievable front end"),
         ("存在可行的 k，使 k−2m ≤ (c+d+ε)L²。波束固定，组合系数可以随方向变化。",
          "Find a feasible k with k−2m ≤ (c+d+ε)L². Beams are fixed, coefficients can depend on the direction."),
         ("只需一种满足误差的设计，省去对所有更小子空间的排除和最优性。",
          "One feasible design suffices. There is no search over all lower-dimensional competitors."),
         ("子空间拼接的误差也计入 1/(2m)，不能把每一块的容差分别用满。",
          "The loss from combining subspaces counts toward the same 1/(2m) tolerance.")),
    node("CD-004-L", "RT4.Lower",
         ("排除过小的预算", "Exclude smaller budgets"),
         ("对所有可行 k，要求 k−2m ≥ (c+d−ε)L²。允许任意复波束，包括非正交设计。",
          "Every feasible k must satisfy k−2m ≥ (c+d−ε)L², including nonorthogonal complex designs."),
         ("只要求必要条件，可以选见证方向或对偶权重，无需构造达到上界的接收机。",
          "Only necessity is at stake. Witness directions or dual weights can suffice without an achieving receiver."),
         ("限制为固定码本或正交波束需要额外论证，不能直接缩小可行域。",
          "Restricting to a codebook or orthogonal beams needs justification under the original feasible set.")),
    node("CD-004-U0", "RT4.BaseUpper",
         ("单个连续频带的构造", "Construct for a contiguous band"),
         ("固定 g = 0，在合并的闭区间上找可行 k，满足 k−2m ≤ (c+ε)L²。",
          "At g = 0 find a feasible k for the merged closed interval with k−2m ≤ (c+ε)L²."),
         ("只有两个外端点，移除了间隔尺度和内端点相互影响。",
          "Only two outer endpoints remain. Neither gap scaling nor inner-edge interactions occur."),
         ("ED03 只控制到 1。还缺达到指定精度的衰减率，以及从有理核到连续导向向量的误差控制。",
          "ED03 bounds the product by 1. Quantitative decay at the required tolerance and control of continuous steering vectors are missing."),
         "ED01 ED02 ED03 ED04"),
    node("CD-004-UD", "RT4.OpenGap",
         ("打开间隔的增量成本", "Bound the cost of opening a gap"),
         ("给定任意可行的无间隔预算 k，找有间隔的可行预算 ℓ，满足 ℓ−k ≤ (d+ε)L²。两次比较的损失上限相同。",
          "Given any feasible no-gap budget k, find a feasible separated budget ℓ with ℓ−k ≤ (d+ε)L² at identical tolerance."),
         ("只比较两个预算的差，允许使用给定的可行性。无需确定单带的绝对最优值，也无需证明增量必要。",
          "Compare a pair of budgets using the given feasibility. Neither the optimal single-band constant nor necessity of the increment is required."),
         ("若必须先求出两种几何的精确最优值，这条拆分就没有降难。重点审查能否直接比较内端点。",
          "Reject this split if it needs both absolute optima first. Review whether a direct inner-edge comparison is possible."),
         "ED01 ED04"),
    node("CD-004-L0", "RT4.BaseLower",
         ("单个连续频带的维数下界", "Obstruct low rank for one band"),
         ("固定 g = 0，任何可行 k 均满足 k−2m ≥ (c−ε)L²。",
          "At g = 0 require k−2m ≥ (c−ε)L² for every feasible k."),
         ("只研究一个区间的下界，无需在间隔变化时跟踪耦合谱。",
          "A single interval suffices. No coupled spectrum needs tracking as a gap changes."),
         ("ED08 预设迹关系和谱下界。仍需在原阵列模型里给出实际权重和相应估计。",
          "ED08 assumes a trace relation and spectral bound. We still need actual weights and estimates for this array."),
         "ED06 ED07 ED08"),
    node("CD-004-LD", "RT4.CloseGap",
         ("闭合间隔能节省多少维数？", "How many dimensions can closing the gap save?"),
         ("给定任意有间隔的可行 ℓ，找无间隔的可行 k，要求 ℓ−k ≥ (d−ε)L²。",
          "For each feasible separated ℓ, find a feasible no-gap k with ℓ−k ≥ (d−ε)L²."),
         ("只要求相对节省的单侧保证。可从已给的有间隔可行性出发，省去绝对常数和逆向构造。",
          "Seek one direction of relative savings from given feasibility, without an absolute constant or the reverse construction."),
         ("两扇区存在公共维度，不能假设正交或把两个局部下界直接相加。特别检查 ν = 0 和 1。",
          "Shared dimensions can invalidate a sum of two local obstructions. Check ν = 0 and 1 without assuming orthogonal sectors."),
         "ED05 ED06 ED07 ED08"),
    node("CD-005", "LCD005_SamplingPhaseTransition.Conjecture",
         ("最优采样数会突然变成约三倍吗？", "Does optimal sampling jump nearly threefold?"),
         ("找到同一组 θ，使两侧所有最优方案的 (S/√C, B/√C) 分别趋近 (a,1/a) 与 (b,1/b)。RT5.Joint 的共同见证尚未找到。",
          "Find the same θ for which every optimum approaches (a,1/a) on the left and (b,1/b) on the right in (S/√C, B/√C). The shared witness in RT5.Joint remains open."),
         ("分别研究在哪个分支、分支内采多少点，以及采样和位数是否用完预算。三者关系到实际采集硬件选择。",
          "Separate which regime wins, how many samples it needs, and how fully the budget is used. These inform different hardware choices."),
         ("三支分别选择参数会使结论失效。临界点、比例窗口和正性都要一并交付，不预先假设相变存在。",
          "Independent choices of parameters are insufficient. The threshold, ratio window and positivity are obligations. No transition is assumed.")),
    node("CD-005-S", "RT5.Switch",
         ("哪侧的方案胜出？", "Which basin wins?"),
         ("对候选 θ，临界点两侧都要有最优方案，且每个最优方案都在该侧选定的半区。",
          "For candidate θ, require an optimum on each side and every optimum to be in its selected basin."),
         ("只判别 x 是否跨过 h，不求精确采样尺度或量化位数。",
          "Decide which side of h contains x, without locating x precisely or finding the bit depth."),
         ("若两个半区的最小误差并列，这个目标失败。半区分界本身没有经验校准资格。",
          "A tie across basins fails this target. The dividing line cannot be fitted separately to each experiment.")),
    node("CD-005-SL", "RT5.LeftWins",
         ("左侧找低采样胜者", "Find a low-sample winner on the left"),
         ("s < s₀ 时，找一个 x < h 的可行方案，其误差半径严格小于所有 x ≥ h 的可行方案。",
          "For s < s₀, find one allowed plan with x < h whose radius is strictly below all allowed plans with x ≥ h."),
         ("只给一侧的竞争见证，无须求出本半区最优解，也无需控制右侧逆转。",
          "One competitor on one side suffices. It need not be locally optimal or handle the reversal on the right."),
         ("候选线性解码器可给上界，对手仍可用任意确定性解码器。离散估计需接回原频谱与量化器。",
          "A linear decoder may supply an upper bound. Opponents may use any deterministic decoder. Connect discrete estimates back to the spectrum and quantizer."),
         "ED09 ED10 ED11 ED12"),
    node("CD-005-SR", "RT5.RightWins",
         ("右侧找高采样胜者", "Find a high-sample winner on the right"),
         ("s > s₀ 时，找一个 x ≥ h 的可行方案，其误差半径严格小于所有 x < h 的可行方案。",
          "For s > s₀, find one allowed plan with x ≥ h whose radius is strictly below all allowed plans with x < h."),
         ("只对低采样对手作下界比较，无须定位高采样半区内的最优点或处理左侧。",
          "Compare against low-sample rivals only. The high-sample optimum and the other side of the cut can remain unknown."),
         ("需要对手的真实同码输入和频谱能量界。抽象的阈值转移尚未给出这些见证。",
          "Rivals need actual colliding records and energy bounds. Abstract threshold transfer supplies neither witness by itself."),
         "ED09 ED11 ED13 ED14 ED15 ED16"),
    node("CD-005-X", "RT5.Localize",
         ("胜出半区内采多少点？", "Locate the sample count within the basin"),
         ("对处在所选半区内的每个全局最优方案，要求 |x−r| < ε。对另一半区不作结论。",
          "Require |x−r| < ε for each global optimum in the designated basin. Leave the rival basin unrestricted."),
         ("只定位采样数，既不判决两个半区的胜负，也不求 B 的极限。",
          "Locate only the sample count, without deciding basin preference or a limit for B."),
         ("需要排除距离恰为 ε 的边界解，数值曲线上的一个最小点不够。",
          "Exclude ties exactly ε away. One visible minimum on a numerical curve is insufficient.")),
    node("CD-005-XL", "RT5.TooFew",
         ("排除采样不足", "Rule out undersampling"),
         ("对所选半区内 x ≤ r−ε 的每个可行方案，找误差严格更小的可行对手。",
          "For every allowed plan in the chosen basin with x ≤ r−ε, exhibit a strictly better allowed competitor."),
         ("只针对缺采样的尾部，可以利用同码信号造成的误差下界，允许对手随方案变化。",
          "Focus on the low-sample tail and collision lower bounds. The competitor may vary with the plan."),
         ("采样少的方案可以有更多位数。必须覆盖这些方案，包括恰好命中量化边界的记录。",
          "Fewer samples may bring more bits. Include such plans and records on quantizer boundaries."),
         "ED09 ED12 ED15 ED16"),
    node("CD-005-XH", "RT5.TooMany",
         ("排除过度采样", "Rule out oversampling"),
         ("对所选半区内 x ≥ r+ε 的每个可行方案，找误差严格更小的可行对手。",
          "For every allowed plan in the chosen basin with x ≥ r+ε, exhibit a strictly better allowed competitor."),
         ("只控制高采样尾部的位数压力，省去另一尾部和跨半区比较。",
          "Study bit pressure only in the high-sample tail. No comparison across basins or the opposite tail is required."),
         ("不能把量化误差上界当作最坏误差下界。还要覆盖低位深和奇数样点数。",
          "A quantization upper bound cannot certify a lower bound. Include shallow bit depths and odd sample counts."),
         "ED09 ED10 ED11 ED14 ED16"),
    node("CD-005-B", "RT5.Budget",
         ("最优方案会浪费固定比例的预算吗？", "Can an optimal plan leave fixed budget slack?"),
         ("在所选半区且 |x−r| < a/2 时，对每个 SB/C ≤ 1−ε 的可行方案找严格更好的可行对手。",
          "In the selected basin with |x−r| < a/2, strictly improve every allowed plan with SB/C ≤ 1−ε."),
         ("只在固定邻域内排除宏观预算浪费，无须决定哪一区胜出、最优 S 或有限 C 下的精确余数。",
          "Only macroscopic slack in a fixed neighborhood matters. No basin selection, exact S or finite remainder is required."),
         ("不同 B 的 2ᴮ−1 个量化区间未必嵌套。不得假设加一位一定严格改善最坏误差。",
          "The 2ᴮ−1 bins at different bit depths need not nest. Adding a bit cannot be assumed to strictly improve worst-case loss."),
         "ED09 ED11 ED13 ED14 ED15 ED16"),
]

SPLITS = [
    split("CD-004", "CD-004-U CD-004-L", "RT4.RootJoin",
          ("核对两边使用同一可行域和同一极限常数。组合还须补齐每个正 m 的可行性、最小值选取及极限推理。",
           "Match feasible sets and constants. The join still owes feasibility and minimum selection at every positive m and the limit argument."),
          ("任意复子空间的下界可能最难。若它还需先构造渐近最优接收机，须退回重拆。",
           "The obstruction for arbitrary complex spans may dominate. Reject if it first needs an asymptotically optimal receiver.")),
    split("CD-004-U", "CD-004-U0 CD-004-UD", "RT4.UpperJoin",
          ("核对连续频带预算能否作为增量问题的输入。两步的维数余量须合在同一个 ε 内，损失阈值保持不变。",
           "Check the contiguous budget is a valid input to the incremental comparison. Both dimension allowances must fit one ε at unchanged loss."),
          ("增量上界能否直接使用无间隔的可行预算，而无需从头解决有间隔的绝对上界？",
           "Can the incremental task use no-gap feasibility without independently rebuilding the entire separated upper bound?")),
    split("CD-004-L", "CD-004-L0 CD-004-LD", "RT4.LowerJoin",
          ("核对相对节省返回的 k 正是单带下界覆盖的预算，并审查每条序列上的余项和量词。",
           "Check the saved budget k lies in the domain of the contiguous lower bound and audit the remainder and quantifiers along every sequence."),
          ("闭合间隔若依赖两个已知最优维数之差，就会循环依赖。需评估直接的相对比较。",
           "Closing the gap would be circular if it required both optimal dimensions. Assess a direct relative comparison.")),
    split("CD-005", "CD-005-S CD-005-X CD-005-B", "RT5.RootJoin",
          ("须共同找到并核验 RT5.Joint 中同一个有效 θ。组合还缺从预算利用率到位深极限的论证，必须保留所有并列最优和原极限次序。",
           "Supply and validate one common θ in RT5.Joint. The bit-depth limit from utilization remains to be justified, preserving all ties and the order of limits."),
          ("阈值及比例窗口的共同见证尚缺。若分支各自调参，或只允许已知最优尺度作输入，应退回。",
           "The simultaneous threshold and ratio witness is missing. Reject independent fits or a requirement to know the optimal scales in advance.")),
    split("CD-005-S", "CD-005-SL CD-005-SR", "RT5.SwitchJoin",
          ("检查左右两侧使用同一个 h，等号只归高采样区。组合须处理整数可行集上的最优解存在性及跨区并列。",
           "Check a common h with equality in the high-sample basin only. The join owes existence over integer plans and exclusion of cross-basin ties."),
          ("两边都只需要一个竞争者。若任一边必须先求完整双侧极限，这个拆法失败。",
           "Each side asks for one competitor. Reject a split requiring the entire two-sided limit for either comparison.")),
    split("CD-005-X", "CD-005-XL CD-005-XH", "RT5.LocalizeJoin",
          ("在同一候选 θ、相同 ε 和固定 s 下，审查两个尾部是否覆盖所选半区内所有违反严格误差带的方案。",
           "For the same θ, ε and fixed s, check whether both tails cover every violation of the strict band within the chosen basin."),
          ("检查两尾的对手构造能否分别处理采样不足和位数不足，且不预设最优解的位置。",
           "Assess separate mechanisms for too few samples and too few bits without assuming the optimizer location.")),
]

NODES.extend(milac_spec.NODES)
SPLITS.extend(milac_spec.SPLITS)
NODES.extend(cd005_l4_spec.NODES)
SPLITS.extend(cd005_l4_spec.SPLITS)
NODES.extend(isac_spec.NODES)
SPLITS.extend(isac_spec.SPLITS)
NODES.extend(air_spec.NODES)
SPLITS.extend(air_spec.SPLITS)

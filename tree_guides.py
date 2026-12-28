"""Human context and scope checks for each existing Lean goal. No changes to theorem statements."""

import milac_spec
import isac_spec
import air_spec
import cd005_l4_spec

# Human question, then a boundary to keep in view when evaluating a candidate answer.
GUIDES = {
    "CD-004": (
        ("两段空间频率的总宽度不变。它们分得越开，接收机要为最差方向多留多少条射频链？",
         "With total spatial-frequency width fixed, how many extra RF chains does separating the sectors cost in the worst direction?"),
        ("每个正整数 m 都要有最小可行链数。极限针对 K−2m，不能用总链数 K 的增长阶代替。",
         "A minimum must exist for every positive m. The limit concerns the excess K−2m, so the growth rate of K alone is insufficient.")),
    "CD-004-U": (
        ("哪种前端在给定链数内，能对两个扇区的所有方向都达到损失要求？",
         "Can a single receiver front end meet the loss budget in every direction of both sectors?"),
        ("先固定波束，再选择方向。只有组合系数可以随方向变化。须控制端点和栅格之间的误差。",
         "Fix the beams before choosing the direction. Only the combining coefficients may adapt. Include endpoints and points between grid samples.")),
    "CD-004-L": (
        ("即使允许任意复波束，哪些过小的硬件预算仍然无法实现？",
         "Which hardware budgets fail even when arbitrary complex beams are allowed?"),
        ("下界必须覆盖全部可行设计。单个码本失效只能淘汰该码本。",
         "The bound must hold across all feasible designs. A failed codebook rules out only that codebook.")),
    "CD-004-U0": (
        ("两个扇区刚好接上时，能否只用单频带预算覆盖整个闭区间？",
         "When the two sectors touch, can a single-band budget cover the entire closed interval?"),
        ("固定 g = 0。检验的是同一前端的连续最坏损失，不能只在 DFT 整数点验算。",
         "Fix g = 0. Check the continuous worst-case loss for one front end, including off-grid directions.")),
    "CD-004-UD": (
        ("已有无间隔的可行预算。打开间隔后，最多再加多少条链就够？",
         "Starting with any feasible no-gap budget, how many more chains suffice when the gap opens?"),
        ("只给定 k 可行，未给定最优 k。新设计可换波束，但不能放宽损失阈值。",
         "The supplied k is feasible and may be nonminimal. Beams may change, but the loss threshold stays fixed.")),
    "CD-004-L0": (
        ("单个连续频带里，主维数 2m 之外的硬件开销能否进一步压缩？",
         "For a contiguous band, how far can hardware cost above 2m be compressed?"),
        ("要约束任意可行 k。若使用谱下界，须在这个阵列里验证相应的迹关系和权重条件。",
         "Account for every feasible k. Any spectral certificate needs its trace and weight conditions established for this array.")),
    "CD-004-LD": (
        ("合上间隔时，最少能从一个可行接收机预算中省下多少条链？",
         "When the gap closes, what minimum saving can be guaranteed from a feasible separated budget?"),
        ("输入是有间隔的可行 ℓ，输出须是无间隔的可行 k。不要颠倒比较方向或预设两段正交。",
         "Start with a feasible separated ℓ and return a feasible contiguous k. Preserve the comparison direction without assuming orthogonal sectors.")),
    "CD-004-JOIN": (
        ("若上界和下界都成立，是否足以得到逐个 m 的最小链数及其极限？",
         "Do the two bounds suffice for a minimum at each m and for the claimed asymptotic law?"),
        ("只验收由 Upper 与 Lower 推出原命题的蕴含。两条界本身各有独立目标。",
         "The goal is the implication from Upper and Lower. Establishing those bounds is separate work.")),
    "CD-004-U-JOIN": (
        ("连续带的构造预算和打开间隔的额外预算，能否合在同一个误差要求下？",
         "Can the contiguous construction and the gap increment meet one common tolerance?"),
        ("检查 BaseUpper 与 OpenGap 的输入输出、ε 余量和序列量词。验收对象是两者到 Upper 的蕴含。",
         "Match the inputs, ε allowances and sequence quantifiers in BaseUpper and OpenGap. The goal is their implication to Upper.")),
    "CD-004-L-JOIN": (
        ("单带下界与闭合间隔的节省量，能否共同约束任意有间隔预算？",
         "Do the contiguous lower bound and the guaranteed saving constrain every separated budget?"),
        ("保持 CloseGap 的可行性方向和 BaseLower 的全称量词。验收对象是两者到 Lower 的蕴含。",
         "Preserve the direction of feasibility in CloseGap and the universal quantifier of BaseLower. The goal is their implication to Lower.")),
    "CD-005": (
        ("记录仪的总比特数固定。带宽略微改变时，最优采样数会不会突然增至约三倍？",
         "With a fixed recording budget, can a small bandwidth change nearly triple the optimal sample count?"),
        ("同时约束最优采样数和位深。先固定 s 让 C 增大，再从两侧靠近 s₀。所有并列最优都要满足。",
         "Control both sample count and bit depth. Increase C at fixed s before taking either limit toward s₀. Include all tied optima.")),
    "CD-005-S": (
        ("临界点两侧，最优方案会从少采样的一侧切换到多采样的一侧吗？",
         "Do optimal plans move from the low-sample basin to the high-sample basin across the threshold?"),
        ("每侧都须有最优方案，并排除跨半区的并列最优。x 恰好等于 h 时属于高采样半区。",
         "Require an optimum on both sides and exclude ties across basins. Equality x = h belongs to the high-sample basin.")),
    "CD-005-SL": (
        ("临界点左侧，能否找到一个低采样方案，严格胜过所有高采样方案？",
         "Below the threshold, can one low-sample plan strictly outperform all high-sample plans?"),
        ("对每个符合条件的 s 和 C，必须由同一个可行方案击败全部高采样对手，不能为每个对手另选方案。",
         "For each qualifying s and C, one feasible plan must beat the entire high-sample basin. Do not choose a different plan for each rival.")),
    "CD-005-SR": (
        ("临界点右侧，能否找到一个高采样方案，严格胜过所有低采样方案？",
         "Above the threshold, can one high-sample plan strictly outperform all low-sample plans?"),
        ("低采样方案可以把省下的预算换成位深。比较时要包含所有允许的整数方案和原解码器类别。",
         "Low-sample rivals may spend their savings on more bits. Include every allowed integer plan and the original class of decoders.")),
    "CD-005-X": (
        ("把注意力限定在指定半区，最优采样数究竟会集中到哪里？",
         "Within the selected basin, where must optimal sample counts concentrate?"),
        ("该目标以全局最优方案落在指定半区为前提，不单独保证此半区有最优解。半区选择由 S 目标处理。",
         "This condition applies to global optima inside the selected basin. It does not itself establish that any optimum is there. S addresses basin selection.")),
    "CD-005-XL": (
        ("采样点太少时，多给每个样本几位，能补回信息损失吗？",
         "When too few samples are taken, can extra bits per sample recover the missing information?"),
        ("要覆盖所选半区内 x ≤ r−ε 的每个可行方案，并给出误差严格更小的对手。只比较线性解码器会改变问题。",
         "Every allowed plan in the chosen basin with x ≤ r−ε needs a strictly better competitor. Restricting the comparison to linear decoders changes the model.")),
    "CD-005-XH": (
        ("采样点太多、每点位数太少时，是否总有更好的分配？",
         "If a plan takes too many samples at too few bits each, must a better allocation exist?"),
        ("要覆盖所选半区内 x ≥ r+ε 的所有可行方案，包括边界和极低位深。比较对象是最坏重构误差半径。",
         "Cover every allowed plan in the chosen basin with x ≥ r+ε, including equality and very low bit depths. Compare worst-case reconstruction radii.")),
    "CD-005-B": (
        ("接近候选采样尺度时，最优方案能否长期浪费固定比例的比特？",
         "Near the proposed sampling scale, can an optimal plan keep wasting a fixed fraction of bits?"),
        ("只在 |x−r| < a/2 的邻域检验。目标排除固定比例的浪费，允许因整数取整而留下少量预算。",
         "The test is local to |x−r| < a/2. It rules out a fixed fraction of unused bits while allowing small integer rounding losses.")),
    "CD-005-JOIN": (
        ("假如一组共同参数已满足三条分支条件，是否足以推出原猜想的两个极限？",
         "If one shared parameter triple meets all three branch conditions, does that imply both limits in the conjecture?"),
        ("本题只检查 RT5.Joint 到原猜想的蕴含。找到满足全部条件的同一组参数，属于 CD-005-JOINT。",
         "This goal checks the implication from RT5.Joint to the original conjecture. Finding a shared triple is the separate CD-005-JOINT target.")),
    "CD-005-S-JOIN": (
        ("固定同一组参数，左右两个严格比较能否推出所有最优方案都在正确的半区？",
         "For a fixed triple, do the two strict comparisons place every optimum in the intended basin?"),
        ("LeftWins 和 RightWins 必须用同一个 t。两侧各自找到的参数未必相容。",
         "LeftWins and RightWins must use the same t. Parameters obtained separately on the two sides may differ.")),
    "CD-005-X-JOIN": (
        ("固定同一组参数，排除采样过少和过多的方案是否足以确定采样尺度？",
         "For one triple, does ruling out both sampling tails suffice to locate the sample scale?"),
        ("TooFew 和 TooMany 必须使用同一个 t。这个目标只检查蕴含关系，未给出任一尾部的误差下界。",
         "TooFew and TooMany must use the same t. This implication supplies no stand-alone error lower bound for either tail.")),
    "CD-005-JOINT": (
        ("能否找到一组共同的临界点和采样尺度，让分支选择、采样定位和预算利用率同时成立？",
         "Can one threshold and one pair of sample scales satisfy basin selection, localization and budget utilization together?"),
        ("只允许一组 θ = (s₀, a, b)。三份各自带存在量词的分支证明，即使都已验收，也不能直接替代这个目标。",
         "Use one θ = (s₀, a, b). Three separately verified existential statements cannot by themselves certify one common witness.")),
    **milac_spec.GUIDES,
    **isac_spec.GUIDES,
    **air_spec.GUIDES,
    **cd005_l4_spec.GUIDES,
}

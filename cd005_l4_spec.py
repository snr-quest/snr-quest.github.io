"""CD-005 Level-4 splits separating minimax duality, extreme-scale elimination, and local basin analysis."""

CASE = "CD-005"
SOURCE = "formal/BitBudgetL4.lean"
NAMESPACE = "RT5L4"

CLOSED = frozenset({"CD-005-SL1", "CD-005-SL2"})

NODES = []
SPLITS = []
GUIDES = {}
POINTS = {}
JOIN_POINTS = {}
TARGET_IDS = set()


def _node(code, decl, points, title, claim, reduction, risk, question, scope):
    tid = f"{CASE}-{code}"
    TARGET_IDS.add(tid)
    NODES.append(dict(
        id=tid,
        target=f"{NAMESPACE}.{decl}",
        title=title,
        claim=claim,
        reduction=reduction,
        risk=risk,
        prerequisites=[],
    ))
    POINTS[tid] = points
    GUIDES[tid] = (question, scope)


def _split(parent_code, child_codes, decl, points, assembly, hardest, question, scope):
    pid = f"{CASE}-{parent_code}"
    jid = f"{pid}-JOIN"
    TARGET_IDS.add(jid)
    SPLITS.append(dict(
        parent=pid,
        children=[f"{CASE}-{c}" for c in child_codes.split()],
        join=f"{NAMESPACE}.{decl}",
        assembly=assembly,
        hardest=hardest,
    ))
    JOIN_POINTS[jid] = points
    GUIDES[jid] = (question, scope)


# --- Children of CD-005-SL ---
_node(
    "SL1", "MinimaxUpper", 100,
    ("线性解码器的极小极大上界", "Linear-decoder minimax upper bound"),
    ("对任意 0 < s < 1/8 和 B ≥ 1，真实最坏误差 radius s p 不超过余弦系数对偶目标下确界 analyticRadius s p。",
     "For every 0 < s < 1/8 and B ≥ 1, the minimax radius s p is bounded above by the infimum analyticRadius s p of linear cosine-polynomial objectives."),
    ("把任意确定性解码器下的函数集合上确界，降成单个线性解码器对 L² 逼近加 L¹ 量化放大的精确解析公式。",
     "Replaces arbitrary deterministic decoders by explicit linear cosine-polynomial estimators with analytic L² + L¹ objective."),
    ("须使用 BitBudget 中 2^B − 1 个以零为中心的均匀量化格与归一化残差增益，不能在增益或余弦系数奇偶上少算常数。",
     "Must use the exact 2^B - 1 zero-centered bins and gainNorm s normalization from BitBudget.lean without dropping factors."),
    ("固定采样与位深方案，余弦线性解码器能否总把最坏中心误差控制在解析目标函数以下？",
     "At fixed sampling and bit depth, do linear cosine-polynomial decoders always keep worst-case center error within the analytic objective?"),
    ("纯逐点函数不等式：不含渐近极限、不依赖候选参数 t，也不涉及跨方案比较。",
     "Pointwise inequality for fixed s and p: no asymptotic limit, no candidate parameter t, and no cross-plan comparison."),
)

_node(
    "SL2", "MinimaxLower", 120,
    ("同码对偶谱的极小极大下界", "Colliding-spectrum minimax lower bound"),
    ("对任意 0 < s < 1/8 和 B ≥ 1，analyticRadius s p 不超过真实极小极大半径 radius s p。",
     "For every 0 < s < 1/8 and B ≥ 1, analyticRadius s p does not exceed the true minimax radius s p (analyticRadius ≤ radius)."),
    ("把未知最优非线性解码器转化为有限维凸对偶，仅需在每个固定方案下构造不可区分单位球频谱。",
     "Reduces arbitrary nonlinear decoders to finite-dimensional convex duality via colliding unit-ball spectra for each fixed plan."),
    ("须确保正负频谱对落在同一量化格内（注意 2^B−1 格边界），且对偶投影回到原带宽内的 L² 容许条件。",
     "Colliding spectra must stay in the exact same quantization bins (respecting bin boundaries) and remain admissible in band s."),
    ("对每个固定方案，能否借助不可区分对偶频谱证明任意确定性解码器都避不开解析下界？",
     "For each fixed plan, can colliding admissible spectra force every deterministic decoder above the analytic dual infimum?"),
    ("仅证明 analyticRadius s p ≤ radius s p 的逐点对偶下界；不涉及最优方案定位或相变位置。",
     "Pointwise duality lower bound only: establishes analyticRadius ≤ radius without choosing a witness or threshold."),
)

_node(
    "SL3", "LeftBeatsBitStarved", 80,
    ("左侧击败极低位深对手", "Left side beats bit-starved plans"),
    ("在 s₀ 左侧邻域内，存在低采样区可行方案 v，其 analyticRadius 严格低于所有 x ≥ 2b 的贫比特方案。",
     "In a left neighborhood of s₀, some allowed low-basin plan v achieves strictly smaller analyticRadius than every bit-starved plan with x ≥ 2b."),
    ("仅比极高采样、每位不足几比特的末尾区域（x ≥ 2b → B ≤ √C/(2b)），只需用常值频谱与 Chebyshev/Bernstein 粗上界即可胜出。",
     "Restricts rivals to bit-starved plans (x ≥ 2b), where B is bounded and coarse constant-spectrum lower bounds suffice against a single Chebyshev competitor."),
    ("对低样本方案使用 analyticRadius，需小心高阶采样时 2^B−1 可能小到 1（B = 1）；不能漏掉 B = 1 的极限情况。",
     "Uses analyticRadius directly and must cover B = 1 plans as C grows, ensuring strict inequality rather than weak ≤."),
    ("在临界点左侧，低采样方案能否凭借解析公式严格压过每位比特数过少（x ≥ 2b）的所有对手？",
     "Below the cut, can one low-sample plan strictly beat all bit-starved rivals with x ≥ 2b under the analytic objective?"),
    ("比较对象限定为 analyticRadius 且仅限 x ≥ 2b 尾部；转回真实 radius 需要 SL1 和 SL2。",
     "Compares analyticRadius on the x ≥ 2b tail only; lifting to true radius requires SL1 and SL2."),
)

_node(
    "SL4", "LeftBeatsHighBasin", 120,
    ("左侧击败高采样半区主体", "Left side beats intermediate high basin"),
    ("在 s₀ 左侧邻域内，存在低采样区可行方案 v，其 analyticRadius 严格低于所有满足 h ≤ x < 2b 的高采样方案。",
     "In a left neighborhood of s₀, some allowed low-basin plan v achieves strictly smaller analyticRadius than every high-basin rival with h ≤ x < 2b."),
    ("对手采样尺度被夹在有限有界区间 [h, 2b) 内且只需处理解析目标函数，彻底甩开 SL1/SL2 凸对偶包袱。",
     "Bounds rival sampling scale to [h, 2b) and works strictly inside the analytic objective without convex-duality overhead."),
    ("左赢见证 v 需与左侧全区竞争，且 s → s₀⁻ 越靠近阈值，两个半区解析目标之差越微弱，不能只在远离 s₀ 处验证。",
     "Near s₀⁻ the gap between the two basins shrinks continuously; the chosen witness v must win everywhere up to |s - s₀| < δ."),
    ("把极低位深尾部与凸对偶拆出后，低采样见证能否在解析目标下压倒 [h, 2b) 内所有高采样对手？",
     "Once bit-starved tails and minimax duality are separated, does a low-sample witness beat all high-basin rivals on [h, 2b) analytically?"),
    ("允许在同一目标内为极低位深与中间高半区各自找同一个或相容的 v（在 SL-JOIN 中合成时要求对整个高半区均成立）。",
     "Restricted to h ≤ x < 2b under analyticRadius; notice SL-JOIN must produce a single witness v beating both ranges simultaneously."),
)

_split(
    "SL", "SL1 SL2 SL3 SL4", "LeftWinsJoin", 60,
    ("把 SL1/SL2 给出 radius = analyticRadius，以及如何从 beats x≥2b 与 beats [h,2b) 合并得到击败全体高采样半区 v 的论证接起来。",
     "Connects minimax equality (SL1 & SL2) with both high-basin ranges (SL3 & SL4) to establish LeftWins t."),
    ("SL3 与 SL4 各自给出满足 x < h 的见证 v；组合条件仍须保证存在同时打败两段高采样区的单一竞争者 v。",
     "SL3 and SL4 each supply an existential witness v; the join must combine them into a single v dominating all x ≥ h rivals."),
    ("极小极大等式与分段胜出能否合并为击败整个高采样半区的单一左侧见证？",
     "Do minimax equality and the two high-basin comparisons combine into one unified LeftWins witness?"),
    ("组合蕴含命题：注意 SL3 与 SL4 是并行存在量词，组合者需在存在单个共胜见证或比较两者优劣后恢复 LeftWins t。",
     "Implication goal: combine analytic equality and both sub-ranges carefully since SL3 and SL4 quantify separate existential winners."),
)

# --- Children of CD-005-SR ---
_node(
    "SR1", "RightBeatsUndersampled", 100,
    ("右侧击败极低采样对手", "Right side beats severely undersampled plans"),
    ("在 s₀ 右侧邻域内，存在高采样区可行方案 v，其 radius 严格低于所有 x < a/2 的极低采样方案。",
     "In a right neighborhood of s₀, some allowed high-basin plan v achieves strictly smaller radius than every severely undersampled plan with x < a/2."),
    ("把对手限制在采样严重不足（x < a/2）的区间，可直接使用短窗口多项式逼近下界而不碰临界切换比较。",
     "Restricts rivals to the severely undersampled range x < a/2, where coarse polynomial approximation bounds beat low-sample plans cleanly."),
    ("当 x 极小时允许位数 B 很高（甚至 B 远超 n），不可忽视大位深高阶截断误差之外的小余项。",
     "With small x, bit depth B can be large; lower bounds must remain valid across all integer n ≥ 0 with (2n+1) ≥ 1."),
    ("在临界点右侧，高采样方案能否严格压过极低采样尾部 x < a/2 的所有方案？",
     "Above the cut, does a high-basin plan strictly outperform every severely undersampled rival with x < a/2?"),
    ("仅比较 x < a/2 的低采样对手；落在 [a/2, h) 的中等低采样方案由 SR2 处理。",
     "Covers x < a/2 rivals only; intermediate low-basin plans in [a/2, h) belong to SR2."),
)

_node(
    "SR2", "RightBeatsLowBasin", 120,
    ("右侧击败低采样半区主体", "Right side beats intermediate low basin"),
    ("在 s₀ 右侧邻域内，存在高采样区可行方案 v，其 radius 严格低于所有满足 a/2 ≤ x < h 的低采样方案。",
     "In a right neighborhood of s₀, some allowed high-basin plan v achieves strictly smaller radius than every low-basin plan with a/2 ≤ x < h."),
    ("对手集中在有界采样尺度区间 [a/2, h) 内，与极大采样或零样本极端边界隔离。",
     "Isolates rivals to the bounded low-basin interval [a/2, h), away from n = 0 extreme boundary pathologies."),
    ("靠近 s₀⁺ 时两个半区竞争最激烈，需准确控制固定带宽窗口外截断与量化余项的平衡。",
     "Near s₀⁺ the two basins are nearly tied; careful balance between window approximation and quantization error is needed."),
    ("在排除极低采样尾部后，高采样见证能否打败 [a/2, h) 内的全部低采样方案？",
     "Once severely undersampled plans are split out, does a high-basin witness beat all rivals in [a/2, h)?"),
    ("针对 a/2 ≤ x < h 且 chosen t true C p 的方案；合并时需同时优于 SR1 和 SR2 两个区间。",
     "Covers a/2 ≤ x < h and chosen t true C p; SR-JOIN reconciles the two existential winners across both ranges."),
)

_split(
    "SR", "SR1 SR2", "RightWinsJoin", 60,
    ("把极低采样（x < a/2）与主体低半区（a/2 ≤ x < h）的高采样胜出结论合并为击败全低半区的 RightWins t。",
     "Combines the undersampled tail (SR1) and low-basin body (SR2) into a single unified RightWins t witness."),
    ("同样需要把两个各自带存在量词 ∃ v 的区间胜出见证合二为一（或择更优者覆盖两个区间）。",
     "Like LeftWinsJoin, must deliver one allowed high-basin witness v that simultaneously defeats both x < a/2 and [a/2, h)."),
    ("两段低采样比较能否共同确立右侧高采样半区的全局胜出见证？",
     "Do the extreme-undersampled and low-basin comparisons merge into RightWins t?"),
    ("组合蕴含命题：注意 SR1 与 SR2 中存在的高采样方案 v 未必直接相同，组合证明需处理如何统一两者的见证。",
     "Conditional implication goal: SR1 and SR2 supply separate witnesses v; the join proof must merge them over all x < h."),
)

# --- Children of CD-005-XL ---
_node(
    "XL1", "TooFewExtremeLeft", 80,
    ("排除左区极低采样尾部", "Rule out extreme undersampling on left"),
    ("在 s₀ 左侧邻域内，任何满足 x < a/2 的可行方案都能被一个更优允许方案严格改进（defeated）。",
     "In a left neighborhood of s₀, every allowed plan with x < a/2 is strictly defeated by another allowed plan."),
    ("专攻左侧极小样本尺度 x < a/2，利用极短窗指数下界即可淘汰，无需估计 a 附近的精细极值斜率。",
     "Isolates the left tail x < a/2 where coarse short-window lower bounds defeat plans without fine analysis near a."),
    ("x < a/2 时 B 可以很大，甚至 n = 0；改进方案只需允许并严格减小 radius。",
     "Includes n = 0 and large B; the defeating competitor merely needs to be allowed and strictly improve radius."),
    ("在左半区极度欠采样（x < a/2）时，是否总能构造严格更好的允许方案？",
     "When a plan is severely undersampled (x < a/2) on the left, can an allowed competitor always beat it strictly?"),
    ("仅限 s < s₀ 且 x < a/2；无需限制竞争对手落在哪个半区。",
     "Applies on the left side of s₀ with x < a/2; the defeating plan may come from any allowed allocation."),
)

_node(
    "XL2", "TooFewNearLeft", 100,
    ("排除左半区邻近欠采样", "Rule out moderate undersampling on left"),
    ("在 s₀ 左侧邻域内，左半区中所有满足 a/2 ≤ x ≤ a − ε 的可行方案都能被严格改进。",
     "In a left neighborhood of s₀, every allowed left-basin plan with a/2 ≤ x ≤ a - ε is strictly defeated."),
    ("尺度被夹在正界闭区间 [a/2, a − ε] 内，与零采样奇点完全分离，专注于左峰 E(β)/√β 左侧的严格下降段。",
     "Confines x to the compact positive range [a/2, a - ε], focusing directly on monotonicity of the left peak without boundary singularities."),
    ("必须对任意 ε > 0 与一致邻域 δ 成立，且竞争对手必须在固定 C 预算内由整点方案实现。",
     "Must hold uniformly for each ε > 0 with integer rounding handled cleanly inside budget C."),
    ("左半区采样尺度落在 [a/2, a − ε] 时，是否总有采样稍多的允许方案严格更优？",
     "Within [a/2, a - ε] on the left basin, is every plan strictly outperformed inside the budget?"),
    ("限定在 s < s₀ 且 a/2 ≤ x ≤ a − ε；另一侧半区的欠采样由 XL3 独立解决。",
     "Left side only on [a/2, a - ε]; right-basin undersampling is decoupled into XL3."),
)

_node(
    "XL3", "TooFewRight", 100,
    ("排除右半区欠采样方案", "Rule out undersampling in right basin"),
    ("在 s₀ 右侧邻域内，高采样半区中所有满足 x ≤ b − ε 的可行方案都能被严格改进。",
     "In a right neighborhood of s₀, every allowed high-basin plan with x ≤ b - ε is strictly defeated."),
    ("彻底将右半区内靠近临界分界 [h, b − ε] 的欠采样论证与左半区剥离，可单独对照右峰 b 处的最优权衡。",
     "Separates right-basin undersampling on [h, b - ε] cleanly from all left-side comparisons."),
    ("这里前提包含 chosen t false C p（即 h ≤ x），不可忽略 x 在高半区左端附近时位数上限与切点差异。",
     "Hypotheses already include h ≤ x ≤ b - ε, isolating right-basin convexity near x = b."),
    ("在 s > s₀ 且方案位于高采样半区 [h, b − ε] 时，能否总找到严格更好的竞争者？",
     "Above s₀ inside [h, b - ε], does a better allowed plan always defeat undersampled allocations?"),
    ("仅限 s > s₀ 且 chosen t false C p；左半区欠采样不在此范围内。",
     "Right side inside the high basin only; left-side undersampling is proved separately in XL1 and XL2."),
)

_split(
    "XL", "XL1 XL2 XL3", "TooFewJoin", 0,
    ("将左极尾、左内段与右半区三块覆盖拼接起来，恢复所有违反 x > r − ε 的 TooFew 条件。",
     "Assembles the left extreme tail, left interior range, and right basin into the full TooFew obligation."),
    ("三项条件刚好划分 left=true 与 left=false 下的全部欠采样区间；组合只涉及区间情况讨论，为无分逻辑练习。",
     "Pure case-split partition of the parameter ranges; unscored logical assembly exercise."),
    ("左右三段欠采样区间能否无缝拼出完整的 TooFew 排除条件？",
     "Do the three undersampling ranges cover the full TooFew t obligation cleanly?"),
    ("无分组合练习：只需把 (s < s₀, x < a/2)、(s < s₀, a/2 ≤ x ≤ a−ε) 与 (s > s₀, x ≤ b−ε) 三种情形拼回 TooFew t。",
     "Unscored practice assembly: check that XL1, XL2, XL3 cover every case of TooFew t."),
)

# --- Children of CD-005-XH ---
_node(
    "XH1", "TooManyLeft", 100,
    ("排除左半区过采样方案", "Rule out oversampling in left basin"),
    ("在 s₀ 左侧邻域内，左半区中所有满足 a + ε ≤ x < h 的可行方案都能被严格改进。",
     "In a left neighborhood of s₀, every allowed left-basin plan with a + ε ≤ x < h is strictly defeated."),
    ("将左峰右侧 [a + ε, h) 单独拆出，只需围绕左峰右侧斜率论证多余采样浪费位深而亏损。",
     "Isolates the bounded upper flank [a + ε, h) of the left basin from the right-basin tails."),
    ("此段方案总样本数不过大、位深仍较高；须证明用多余样本换取位数时误差严格下降。",
     "Rivals remain in the high-bit regime below h; show bit-depth trading strictly beats oversampling."),
    ("在左半区中采样超过 a + ε（但未过半区分界 h）时，是否总能通过减少采样、加长位深严格获胜？",
     "Inside the left basin above a + ε, can reducing samples in favor of more bits strictly improve the radius?"),
    ("仅限 s < s₀ 且 chosen t true C p；右半区所有过采样由 XH2 与 XH3 处理。",
     "Covers left side in [a + ε, h) only; right-side oversampling lives in XH2 and XH3."),
)

_node(
    "XH2", "TooManyNearRight", 100,
    ("排除右半区邻近过采样", "Rule out moderate oversampling on right"),
    ("在 s₀ 右侧邻域内，高采样半区中所有满足 b + ε ≤ x < 2b 的可行方案都能被严格改进。",
     "In a right neighborhood of s₀, every allowed high-basin plan with b + ε ≤ x < 2b is strictly defeated."),
    ("将右峰右侧限制在紧凑区间 [b + ε, 2b)，避免与比特耗尽导致 B = 1 的极限长尾混在一起。",
     "Restricts oversampling to [b + ε, 2b), separating slope analysis near b from the B = 1 bit-starved tail."),
    ("此区间接近低位深边界，需仔细验证整数位数取整对误差半径的精确改进。",
     "Integer bit-depth rounding matters near the low-bit regime below x < 2b."),
    ("高采样半区落入 [b + ε, 2b) 时，是否总有采样更接近 b 且位深更高的方案严格胜出？",
     "For b + ε ≤ x < 2b on the right side, is every oversampled plan strictly beaten by a closer allocation?"),
    ("仅涵盖 [b + ε, 2b) 内高半区过采样；x ≥ 2b 的极度过采样独立交由 XH3。",
     "Covers [b + ε, 2b) only; x ≥ 2b belongs to XH3."),
)

_node(
    "XH3", "TooManyExtremeRight", 80,
    ("排除右区极高过采样尾部", "Rule out bit-starved oversampling tail"),
    ("在 s₀ 右侧邻域内，任何满足 2b ≤ x 的极度过采样方案都能被一个更优允许方案严格改进。",
     "In a right neighborhood of s₀, every allowed plan with 2b ≤ x is strictly defeated by another allowed plan."),
    ("只需证明每位比特太少（x ≥ 2b 时每位不足高精所需位数）在常值频谱测试下无法与标准右峰方案竞争。",
     "Exploits severe bit starvation (x ≥ 2b) where elementary constant-spectrum quantization bounds defeat every plan."),
    ("必须涵括所有 B ≥ 1 的允许方案（包括 B = 1、极小 ε_B⁻¹），并保证预算充足使竞争者切实可行。",
     "Must apply even at B = 1 with arbitrarily large sample count S ≤ C."),
    ("在右半区极度过采样且每位比特极少（x ≥ 2b）时，是否总被合适位深的允许方案严格击败？",
     "When a plan takes at least 2b√C samples on the right, is it always defeated due to insufficient bit depth?"),
    ("仅关注 x ≥ 2b 的极长尾，与左半区或 b 附近的精细导数无关。",
     "Focuses solely on the x ≥ 2b bit-starved tail, independent of fine behavior near a or b."),
)

_split(
    "XH", "XH1 XH2 XH3", "TooManyJoin", 0,
    ("将左半区过采样、右邻近过采样与右极高过采样三段区间拼回完整的 TooMany t。",
     "Partitions oversampled plans across left and right basins into the full TooMany t obligation."),
    ("三个子区间恰好完全覆盖 left=true 与 left=false 下的 x ≥ r + ε；组合过程为纯一阶逻辑分情况练习。",
     "Exact partition of all oversampling cases; unscored logical assembly exercise."),
    ("三段过采样排除条件能否无缝恢复完整的 TooMany 命题？",
     "Do the three oversampling targets assemble directly into TooMany t?"),
    ("无分组合练习：按 left 布尔值和 x 与 2b 的大小分情形即可从 XH1、XH2、XH3 推出 TooMany t。",
     "Unscored practice assembly: split on left and x < 2b to derive TooMany t from XH1, XH2, XH3."),
)

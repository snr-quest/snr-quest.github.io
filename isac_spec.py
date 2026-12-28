"""CD-009 · open bistatic ISAC conjecture and proposed Research Tree. No proof dependencies."""

CASE = "CD-009"
PROJECT = "L-CD-009-ISAC-Reference-Bits"
SOURCE = "formal/ISACTree.lean"
TARGET = "LCD009_ISACReferenceBits.Conjecture"
CONTEXT = (
    "N ≥ 2，L = log₂(N²)。X、Z 为独立的标准复高斯向量。单个目标的循环时延和多普勒在 N² 个格点上均匀分布，一帧共用一个未知的均匀相位。固定每样本信噪比 γ > 0 和联合错误率上限 0 < ε < 1/2。只发 b 比特的 f(X)，接收端只见摘要与回波。q 满足 Φ(q) = 1−ε，center 是猜想的前两项。A 校准分位数，B 研究可达性，C 研究必要性。子题是待检验的路线，失败不能直接否定原题。",
    "N ≥ 2, L = log₂(N²). X and Z are independent standard complex Gaussian vectors. One uniform grid pair among N² shifts and one unknown uniform phase per block. Fix per-sample SNR γ > 0 and joint error tolerance 0 < ε < 1/2. Send only b bits f(X). The receiver sees this message and the echo. Φ(q) = 1−ε and center is the two-term prediction. A calibrates q, B studies achievability and C studies necessity. A failed route alone does not refute the root.")

SPEC = dict(
    slug="isac", module="ISAC", target=TARGET, path="location", from_id="crb-v1",
    title=("双基地 ISAC 的参考比特预算猜想", "Reference bits for bistatic ISAC"),
    question=("没有发射数据，补多少比特能同时测对时延和多普勒？",
              "How many reference bits does a sensing station need to recover both delay and Doppler?"),
    summary=("一座基站发数据，另一座只收到目标回波。固定每样本信噪比，研究识别正确格点所需的最短单向摘要，以及提高可靠性多花的比特。",
             "One station transmits data and another hears only the echo. At fixed per-sample SNR, what is the shortest one-way summary for joint grid recovery, and how much extra does reliability cost?"),
    context=("在双基地通感一体化（ISAC）系统里，发射站知道这一帧发了什么，感知站却没有这份参考。两站可以事先约定算法，发射站再通过无误码链路发送一份摘要。设计这条链路时，工程师需要知道，候选格点变多、允许的错误变少，各自需要多大的传输预算。",
             "In bistatic integrated sensing and communication (ISAC), the transmitter knows the data waveform. The sensing station lacks that reference. The stations can agree on a method in advance, then send a summary over a noiseless link. How much link capacity per block should engineers reserve as the grid grows or the required reliability rises?"),
    formula="b_N^*(ε,γ) = (1+γ)L/γ + √(2(1+γ)L) Φ⁻¹(1−ε)/(γ√(ln 2)) + o(√L)",
    claim=("固定 γ > 0、0 < ε < 1/2，记 L = log₂(N²)，Φ 为标准正态分布函数。猜想对所有充分大的帧长 N，最小整数预算存在，且它与前两项之差除以 √L 后趋于零。第一项反映搜索规模，第二项预测提高联合正确率要付出的代价。",
           "Fix γ > 0 and 0 < ε < 1/2. Write L = log₂(N²) and let Φ be the standard normal CDF. The conjecture predicts a finite minimum integer budget for all sufficiently large N. Its difference from the first two terms, divided by √L, tends to zero. The two terms capture search size and the price of reliability."),
    example=dict(
        caption=("同一帧，改变正确率要求 · N = 1,024，0 dB", "Same block, different reliability · N = 1,024, 0 dB"),
        columns=[("联合正确率", "Success"), ("主项", "Leading"), ("修正", "Extra"), ("两项之和", "Sum")],
        rows=[["90%", "40", "+13.77", "53.77"], ["99%", "40", "+24.99", "64.99"]],
        note=("单位为比特。两项预测相差约 11.2 比特。余项在这个帧长下没有已知保证，表中数值不能当作可靠性承诺。",
              "Values in bits. The two predictions differ by about 11.2 bits. The remainder is uncontrolled at this block length, so these values cannot guarantee reliability.")),
    model=[
        ("同一帧回波", "One shared echo",
         "N ≥ 2。两站同步，只有一个目标。Yₜ = √γ exp(i(Θ + 2πνt/N)) X[(t−τ) mod N] + Zₜ。时延 τ 与多普勒 ν 在 {0,…,N−1}² 上联合均匀。所有候选都使用同一帧数据。Θ 在 [0,2π) 上均匀且全帧不变。Lean 用 [0,1) 上的圈数乘 2π 表示相位。",
         "N ≥ 2. Two synchronized stations, one target. Yₜ = √γ exp(i(Θ + 2πνt/N)) X[(t−τ) mod N] + Zₜ. The delay–Doppler pair is uniform on {0,…,N−1}². All hypotheses act on the same block. Θ is uniform on [0,2π) and constant across the block. Lean multiplies a uniform turn in [0,1) by 2π."),
        ("波形与噪声", "Waveform and noise",
         "所有 Xₜ 和 Zₜ 独立同分布于 CN(0,1)，实部、虚部独立且方差各为 1/2。波形、噪声、格点、相位相互独立。γ 是已知的每样本线性信噪比，总期望回波信号能量随 N 增长。",
         "All Xₜ and Zₜ are independent CN(0,1), with independent real and imaginary parts of variance 1/2. The waveform, noise, grid pair and phase are mutually independent. γ is a known per-sample SNR in linear units. Expected signal energy per block grows with N."),
        ("只计参考链路", "Reference link only",
         "发射站仅根据 X 发送 M = f(X)，最多 2ᵇ 个取值。接收站仅根据 (M,Y) 返回一对格点。双方预先选定任意可测函数，计算量不限。无导频、直达参考、已解码数据或反馈，不为感知改写波形。",
         "Send M = f(X) with at most 2ᵇ values. The receiver returns a grid pair using only (M,Y). The maps may be any measurable functions agreed in advance, with unlimited computation. No pilots, direct reference, decoded data, feedback or waveform redesign."),
        ("最小预算", "Minimum budget",
         "两坐标全对才成功，对全部随机量取平均。公式左侧是达到正确率 ≥ 1−ε 的最小非负整数比特数，不可达时视为 +∞。Lean 直接要求充分大时存在可行的 b，且所有更小的整数均不可行。",
         "Both coordinates must be correct. Average over all randomness. The left side is the smallest nonnegative integer attaining success ≥ 1−ε, or +∞ when infeasible. Lean requires eventual existence of a feasible b with every smaller integer infeasible."),
    ],
    boundary=("单个算法失效或一个有限帧长的偏差都不足以否定猜想。随机码本和二元高斯比较是可替换的子题路线。原题不假设这些路线成功，也不覆盖固定总能量、连续离格、多目标、杂波或有限星座。下列文献只提供研究背景。",
              "One algorithm failing or one finite-length discrepancy cannot refute the asymptotic optimum. Random banks and Gaussian comparison are optional routes. The root assumes neither and excludes fixed total energy, off-grid parameters, multiple targets, clutter and finite constellations. The references give background only."),
    bridge=("分布式感知 × 高斯概率", "Distributed sensing × Gaussian probability",
            "FL-002 关注定位精度依赖哪些假设。这里固定观测模型，改变感知站能拿到的参考信息量。A 研究可靠性刻度，B 尝试给出可用的摘要，C 研究所有摘要都绕不开的下界。两题的误差指标不同。",
            "FL-002 examines assumptions behind localization precision. Here the observation model is fixed and the amount of reference information changes. A calibrates reliability, B seeks a usable summary and C asks what all summaries must pay. The error criteria differ."),
    related=[("L-FL-002-Near-Field-CRB", "formal/crb.html")],
    sources=[
        ("Zhao et al. · Data-aided target localization in multistatic ISAC", "https://arxiv.org/abs/2607.10115"),
        ("Weiss, Kochman & Wornell · Baseband compression and time-delay estimation", "https://arxiv.org/abs/2412.18334"),
        ("Weiss · Extremum compression and detection of a delayed signal", "https://arxiv.org/abs/2607.10874"),
    ],
)


NODES, SPLITS, GUIDES, POINTS, JOIN_POINTS = [], [], {}, {}, {}


def key(code):
    return CASE + ("-" + code if code else "")


def goal(code, decl, points, title, question, claim, reduction, risk, scope):
    tid = key(code)
    NODES.append(dict(id=tid, target="RT9." + decl if code else TARGET, title=title,
                      claim=claim, reduction=reduction, risk=risk, prerequisites=[]))
    GUIDES[tid] = (question, scope)
    POINTS[tid] = points


def plan(code, children, decl, assembly, hardest, question, scope):
    tid = key(code)
    SPLITS.append(dict(parent=tid, children=[key(c) for c in children.split()],
                       join="RT9." + decl, assembly=assembly, hardest=hardest))
    GUIDES[tid + "-JOIN"] = (question, scope)
    JOIN_POINTS[tid + "-JOIN"] = 0


goal("", "", 500, SPEC["title"], SPEC["question"], SPEC["claim"],
     ("分开检查分位数、预算可达性和普遍必要性。原题接受任何符合模型的路线。",
      "Separate calibration, achievability and universal necessity. The root accepts any route consistent with the model."),
     ("把回波改成独立副本、改为固定总能量，或只对一种编码器取最优，都会改变问题。",
      "Independent echo replicas, fixed block energy or optimizing a restricted code family change the problem."),
     ("要证明全体可测方案的最小整数预算具有指定的两项渐近式，且最终可行。",
      "The target concerns eventual feasibility and the two-term asymptotic minimum over all measurable schemes."))

goal("A", "Calibration", 0, ("可靠性与分位数", "Reliability calibration"),
     ("给定联合正确率，公式中的 q 确定吗？", "Does a required success rate determine q?"),
     ("标准正态分布函数连续、严格递增，且每个允许的 ε 都有唯一 q 满足 Φ(q) = 1−ε。",
      "The standard normal CDF is continuous and strictly increasing, with a unique q at 1−ε for every allowed ε."),
     ("只涉及一维高斯分布，供上界与下界共用。", "A scalar Gaussian question shared across both bounds."),
     ("存在性不能从唯一性推出。", "Uniqueness alone does not supply existence."),
     ("练习。给出完整的 Calibration，包括连续性和严格单调性。", "Practice. Cover all of Calibration, including continuity and strict order."))

goal("A1", "CdfContinuity", 0, ("正态分布函数连续性", "Continuity of the normal CDF"),
     ("微调门限会让概率跳变吗？", "Can a tiny threshold change cause a jump?"),
     ("证明 x ↦ P[G ≤ x] 在实线上连续，G 为标准正态。", "Show continuity on ℝ of x ↦ P[G ≤ x] for a standard normal G."),
     ("只处理有限实数处的连续性。", "Focus on continuity at finite real arguments."),
     ("单侧连续只覆盖一半要求。", "One-sided continuity is insufficient."),
     ("入门练习。目标只有 Continuous phi，使用 ISAC.lean 的闭半直线定义。",
      "Starter exercise. Target only Continuous phi for the closed half-line definition in ISAC.lean."))

goal("A2", "CdfOrder", 0, ("阈值的严格次序", "Strict order of thresholds"),
     ("两个不同的有限阈值能给出相同的正态概率吗？", "Can distinct finite thresholds have equal normal probabilities?"),
     ("对任意实数 x < y，要求 Φ(x) < Φ(y)。", "Require Φ(x) < Φ(y) for every pair x < y."),
     ("只检验概率的严格次序，可复用于两侧的可靠性比较。", "Isolate strict order for reliability comparisons on both sides."),
     ("非严格单调不保证分位数唯一。", "Weak monotonicity leaves open a plateau."),
     ("练习。验收 StrictMono phi，无需研究任何编码器。", "Practice. The target is StrictMono phi with no encoder involved."))

goal("A3", "CdfLimits", 0, ("正态分布的两端", "Normal CDF endpoints"),
     ("门限向两端移时，能覆盖整个概率区间的内部吗？", "What happens to normal probabilities at the two ends of the real line?"),
     ("Φ 在负无穷处趋于 0，在正无穷处趋于 1。", "Φ tends to 0 at negative infinity and to 1 at positive infinity."),
     ("只需两个极限，不要求收敛速度。", "Two limits without convergence rates."),
     ("两个方向都要覆盖，阈值在实数上变化。", "Both directions use real-valued thresholds."),
     ("入门练习。验收两个 Tendsto 的合取。", "Starter exercise. Verify the conjunction of both Tendsto statements."))

goal("B", "Achievability", 200, ("多少比特足够", "Achievable budget"),
     ("怎样保证感知站拿到足够的参考信息？", "Can the receiver get enough reference information within budget?"),
     ("给定 A，对任意 δ > 0，充分大时存在可行整数 b ≤ center + δ√L。",
      "Given A, for every δ > 0 there is eventually a feasible integer b ≤ center + δ√L."),
     ("只需要一个可行方案。子题提议预先固定随机码本中的一次抽样，原题不限制码本。",
      "One scheme suffices. The proposed route fixes one draw of a random bank in advance. The root allows other designs."),
     ("不能逐帧免费共享新码本，也不能让发射端看到回波。", "No free per-block bank updates or echo access at the transmitter."),
     ("允许独立构造。最终要回到 Scheme 的可测单向映射，并覆盖所有充分大的帧长。",
      "Alternative constructions are welcome. Return to measurable one-way Scheme maps for all sufficiently large blocks."))

goal("B1", "Rules", 0, ("可测的搜索规则", "Measurable search rules"),
     ("码字和格点并列最优时，能合法地选出一个吗？", "Can ties be resolved measurably for both codewords and grid pairs?"),
     ("对每个 N ≥ 2 和 b，存在可测的最大投影编码器及最大移位评分解码器。",
      "For every N ≥ 2 and b, there exist measurable maximizers for encoding and shifted-score decoding."),
     ("只检查映射是否合法，码本可任意给定。", "Only the validity of the maps matters, for an arbitrary bank."),
     ("码本也是函数的输入，可测性必须覆盖它。", "Joint measurability includes the bank."),
     ("练习。两种选择都对所有输入成立，包括并列和零向量。", "Practice. Require both rules for every input, including ties and zeros."))

goal("B11", "FiniteSelector", 0, ("有限候选的可测选择", "Measurable finite selection"),
     ("能否为有限组可测分数选择一个始终得分最高的索引？", "Can we measurably select an index of maximum score?"),
     ("任意非空有限索引集上的可测实值评分族，都有可测的逐点最大化选择。",
      "Every family of measurable real scores on a finite nonempty index set has a measurable pointwise maximizer."),
     ("剥离无线模型，得到可以复用于其他搜索器的命题。", "A reusable selection question independent of the waveform model."),
     ("每个输入都存在最优项还不够，选择函数本身必须可测。", "Pointwise existence leaves the measurability of the selected index open."),
     ("练习。只处理一般有限索引集及可测输入空间。", "Practice. Work solely with a finite index set and a measurable input space."))

goal("B12", "MeasurableScores", 0, ("两类评分的可测性", "Measurability of both scores"),
     ("归一化投影和移位匹配能作为概率事件的输入吗？", "Are normalized projections and shifted matches measurable?"),
     ("固定候选后，编码评分与解码评分分别对其全部输入联合可测。",
      "For each fixed candidate, both encoding and decoding scores are jointly measurable in their inputs."),
     ("无需处理谁赢得搜索或其概率。", "Ignore the winner and its distribution."),
     ("Lean 中零分母也有定义，不能直接假设所有行都非零。", "Division is total in Lean. Zero rows stay in the domain."),
     ("练习。检查两个评分族，保留编码索引作为解码侧输入。", "Practice. Cover both score families with the message index as decoder input."))


goal("B2", "TruePeak", 150, ("真实格点的命中率", "Hit rate at the true pair"),
     ("真实格点能比要求的正确率多留出一点余量吗？", "Can a true-pair hit leave some reliability headroom?"),
     ("给定 A，在 bitsUp 预算和指定门限下，所有合法选择器的真峰命中率最终至少为 1−ε+c，其中 c > 0 与 N 无关。",
      "Given A, at bitsUp and the specified threshold, every valid selector eventually has true-hit probability ≥ 1−ε+c for some c > 0 independent of N."),
     ("只研究正确候选，暂不比较其他峰。", "Only the correct candidate is tested."),
     ("余量须对所有充分大帧长及选择器一致，不能随帧长消失。", "The same margin must survive across all large blocks and selectors."),
     ("概率按随机码本和原始实验联合计算，真峰要严格越过门限。",
      "Average over both the bank and the original experiment. A true hit must strictly exceed the threshold."))

goal("B21", "BankCoverage", 120, ("随机码本的覆盖", "Random bank coverage"),
     ("整本码字都不够贴合发射波形的概率会消失吗？", "Will the risk that every bank entry misses the waveform vanish?"),
     ("在 bitsUp 个比特下，所有归一化投影都小于 alignment 的概率趋于零。",
      "At bitsUp bits, the probability that all normalized projections fall below alignment tends to zero."),
     ("只用发射向量与独立高斯码本，没有接收噪声和格点。", "Use just the data vector and independent Gaussian bank, without receiver noise or grid."),
     ("所有码字面对同一个 X。不能替每个码字重抽 X。", "All entries face the same X. Do not redraw it for each entry."),
     ("控制 miss 的极限并保留指定余量 L⁻¹ᐟ⁴，q 可为任意实数。",
      "Control the miss limit with the prescribed slack L⁻¹ᐟ⁴ for every real q."))

goal("B22", "ThresholdMargin", 0, ("取整后的门限余量", "Threshold margin after rounding"),
     ("把预算向上取整后，标准化信号强度还有多少余量？", "How much normalized headroom survives integer rounding?"),
     ("对固定 γ > 0、δ > 0、实数 q，alignment 最终为正，标准化差距最终至少为 q + δ·scale(γ)/4。",
      "For fixed γ > 0, δ > 0 and real q, alignment is eventually positive and the normalized gap is eventually ≥ q + δ·scale(γ)/4."),
     ("只处理对数、平方根和整数上取整，可独立于概率模型验算。",
      "A scalar problem on logarithms, square roots and ceilings, independent of the probability model."),
     ("bitsUp 使用 δ/2，两处 slack 以及自然对数换底都保留。", "Keep δ/2 in bitsUp, both slack terms and the log conversion."),
     ("分析练习。目标是两条最终成立的不等式，不需要对整个搜索器估计成功率。",
      "Analysis exercise. Check the two eventual inequalities without estimating search success."))

goal("B23", "NoiseProjection", 120, ("真峰的有限帧噪声界", "Finite-block noise at the true peak"),
     ("给定码本失配概率，能控制一次真峰越过门限的概率吗？", "Does a coverage guarantee control the chance of a true hit?"),
     ("任意有限帧、可测最大化选择器和 u > 0 下，命中率至少为 (1−miss)Φ(√2(√γu−t))。",
      "For any finite block, measurable maximizing selector and u > 0, bound the hit rate below by (1−miss)Φ(√2(√γu−t))."),
     ("只比较两个有限维事件，无需处理极限或其他格点。", "Compare two finite-dimensional events without limits or other grid points."),
     ("选出的码字依赖 X，目标相位仍未知，噪声的单实维方差为 1/2。", "The selection depends on X, the phase is hidden and one real noise coordinate has variance 1/2."),
     ("保留原命中事件中的严格大于，允许任意实门限 t。", "Keep the strict hit event for any real threshold t."))

goal("B3", "WrongPeaks", 180, ("整张格点图的误警", "False alarms across the grid"),
     ("同一帧产生的错误匹配，会不会有一个越过门限？", "Can any wrong match on the single shared block cross the threshold?"),
     ("在 bitsUp 预算下，任一错误格点达到门限的总概率趋于零，且对所有合法选择器一致。",
      "At bitsUp, the probability that any wrong pair reaches threshold vanishes uniformly over valid selectors."),
     ("只约束错误峰的并事件，不要求真峰命中或提取确定码本。", "The target is a union of false alarms without a hit guarantee or fixed-bank extraction."),
     ("N²−1 个错误候选共享码字、波形和回波，单格点的小概率不够。",
      "The N²−1 wrong pairs share a codeword, waveform and echo. A small single-pair probability is insufficient."),
     ("难点。保留任意帧长，包括合数 N，及门限处的等号。", "Advanced. Include composite block lengths and equality at the threshold."))

goal("B4", "FixedBank", 100, ("固定一份双方预知的码本", "One pre-agreed bank"),
     ("平均表现足够好时，能选定一份不随当前数据变化的码本吗？", "Can good average performance yield one bank fixed before transmission?"),
     ("若命中率减误警率严格高于 1−ε，存在固定码本和对应的可测方案达到目标。",
      "If hits minus false alarms exceed 1−ε, one fixed bank and its measurable scheme attain the target."),
     ("只在一个固定帧长和预算下研究从平均到确定方案的转换。", "Study average-to-fixed conversion at a single block length and budget."),
     ("同一份码本必须同时用于两端，并且不能额外传递选择器内部信息。",
      "Both maps must use the same bank without sending internal selection information."),
     ("需给出两端与原规则逐点一致的 Scheme 和成功率要求，不涉及渐近式。",
      "The Scheme must agree pointwise with both rules and meet the success requirement. No asymptotics."))

goal("C", "Converse", 200, ("任何方案都需要多少比特", "Necessary budget for every scheme"),
     ("更聪明的摘要能否始终省下一段 √L 量级的预算？", "Could clever summaries consistently save a fixed multiple of √L?"),
     ("给定 A，对任意 δ > 0，充分大时所有 b ≤ center − δ√L 均不可行。",
      "Given A and any δ > 0, eventually every b ≤ center − δ√L is infeasible."),
     ("只需排除低预算，允许任意可测单向编码和解码。", "Only rule out low budgets, allowing any measurable one-way encoder and decoder."),
     ("只排除 B 分支中的算法，仍然可能遗漏更好的方案。", "Excluding only the proposed B construction leaves other schemes open."),
     ("可采用独立论证。N 的起点对同一参数下的全部低预算同时有效。",
      "Independent routes are welcome. The onset in N must work simultaneously for all low budgets."))

goal("C1", "FiniteBound", 150, ("有限帧成功率上界", "Finite-block success bound"),
     ("能用一个二元高斯概率统一限制所有方案吗？", "Can a bivariate Gaussian probability bound every scheme?"),
     ("对任意 N ≥ 2、b、γ > 0 和方案，成功率至多为 2ᵇ profile(ρ,2⁻ᵇ,N⁻²)，ρ = √(γ/(1+γ))。",
      "For N ≥ 2, all b, γ > 0 and schemes, success is at most 2ᵇ profile(ρ,2⁻ᵇ,N⁻²), with ρ = √(γ/(1+γ))."),
     ("不涉及取极限、误差反解或寻找可行编码。", "No limit, inversion of the target error or code design."),
     ("要覆盖非均匀消息、空分区及常量消息。", "Allow unequal message probabilities, empty cells and constant messages."),
     ("该上界是候选工具。单个有限帧反例只会否定这条路线。", "This is a candidate tool. A finite counterexample here would rule out this route alone."))


goal("C11", "CellComparison", 160, ("单个判决区域的高斯比较", "Gaussian comparison for one cell"),
     ("一个消息和一个正确格点的联合概率能有多大？", "How likely can one message and one correct pair be together?"),
     ("对每个消息 i 和格点 d，jointMass ≤ N⁻² profile(ρ,encMass,decMass)。",
      "For each message i and pair d, jointMass ≤ N⁻² profile(ρ,encMass,decMass)."),
     ("只处理单个编码区域和单个判决区域，不优化分区大小。", "Compare one encoding region and one decision region without optimizing their sizes."),
     ("decMass 用独立的同方差参考回波计算。真实联合事件仍包含未知相位与原来的移位。", "decMass uses a separate equal-variance echo marginal. The joint event retains the random phase and original shift."),
     ("难点。profile 是相关标准实高斯对的分位概率。比较必须适用于任意可测区域。",
      "Advanced. The profile uses correlated real standard normals on probability scales. Cover arbitrary measurable cells."))

goal("C12", "AverageProfile", 120, ("非均匀分区的平均界", "Averaging unequal cells"),
     ("偏向少数消息或格点，会让标量上界更大吗？", "Can favoring some messages or grid cells increase the scalar bound?"),
     ("对任意概率向量和逐行归一的非负矩阵，profile 的双重求和不超过均匀取值时的总和。",
      "For a probability vector and a row-stochastic matrix, the sum of profiles is at most its value at uniform entries."),
     ("有限数组命题，脱离波形、移位和方案的可测性。", "A finite-array question independent of waveforms, shifts and scheme measurability."),
     ("允许概率等于 0 或 1，每行可有不同的判决分布。", "Include masses of 0 and 1 and distinct decision distributions across rows."),
     ("索引长度 m,k 可为任意正整数，须覆盖所有 0 < ρ < 1。", "Both lengths m,k range over positive integers and ρ ranges over (0,1)."))

goal("C13", "CellAccounting", 0, ("判决区域的概率记账", "Accounting for decision cells"),
     ("分开统计每个消息与格点后，还能还原正确率吗？", "Can cell counts recover the original success probability?"),
     ("编码概率之和与各行判决概率之和均为 1，所有正确联合事件的概率之和等于原成功率。",
      "Encoding masses and each row of decision masses sum to one. The correct joint masses sum to the original success probability."),
     ("只检验有限分区及其概率，不需要高斯比较不等式。", "Only finite partitions and their masses are involved."),
     ("三类概率分别对应不同的抽样空间，不可直接把边缘概率相乘。", "Three different experiments are involved. Products of marginals cannot replace joint masses."),
     ("练习。针对任意可测 Scheme 提交三项等式，保留 b = 0。",
      "Practice. Check all three equalities for arbitrary measurable schemes, including b = 0."))

goal("C2", "LowBudget", 140, ("低预算下的严格缺口", "Strict gap below budget"),
     ("在两项预测下方，标量上界真的会低于目标吗？", "Below the two-term prediction, does the envelope fall short?"),
     ("给定 A，充分大时每个 b ≤ center − δ√L 的 envelope 都严格低于 1−ε。",
      "Given A, eventually the envelope is strictly below 1−ε for each b ≤ center − δ√L."),
     ("只研究显式的二元正态函数，完全移除编码器和回波。", "A scalar bivariate normal function replaces the code and echo in this question."),
     ("要同时排除所有更低的整数预算。非严格上界不足以排除达标。", "Cover every smaller integer budget simultaneously. Equality still permits success."),
     ("保留每个正 δ 以及二阶系数，不能只给对数主项。", "Keep every positive δ and the second-order coefficient. The leading term alone is insufficient."))

goal("C21", "MoreBits", 80, ("标量上界的单调性", "Monotonicity of the envelope"),
     ("可用比特增加时，比较函数会反向下降吗？", "Could the comparison function decrease as bits increase?"),
     ("对固定 γ > 0、N ≥ 2，函数 b ↦ envelope γ N b 在自然数上单调不减。",
      "At fixed γ > 0 and N ≥ 2, the envelope is nondecreasing in the natural budget b."),
     ("单独检验一个标量序列，没有方案或极限。", "Test one scalar sequence without schemes or limits."),
     ("最优正确率单调并不能保证候选上界单调。", "Monotonicity of optimal success does not imply monotonicity of this bound."),
     ("包括第一个预算 b = 0 及其完整概率单元。", "Include b = 0 and its full-mass cell."))

goal("C22", "RareQuantiles", 130, ("两个小概率的分位数", "Two rare-event quantiles"),
     ("消息和格点的概率都很小时，标准化分位数差趋向哪里？", "Where does the normalized quantile gap go as both masses shrink?"),
     ("给定 A，取 p = 2⁻ᵇ、r = N⁻²、b = bitsDown。要求存在对应的正态分位数序列 x,y，x 趋于负无穷且标准化差趋于 q−δ·scale(γ)。",
      "Given A, take p = 2⁻ᵇ and r = N⁻² with b = bitsDown. Seek corresponding normal quantile sequences x,y with x tending to negative infinity and normalized gap tending to q−δ·scale(γ)."),
     ("只需一维正态尾部和整数下取整，不涉及联合分布。", "Only univariate normal tails and integer rounding enter."),
     ("分位数方程只要求最终成立，以允许小帧长下 p = 1。", "Quantile equalities are eventual to allow p = 1 for small blocks."),
     ("检验两个分位数方程和两个极限，q 取遍实数。", "Cover both quantile equations and both limits for every real q."))

goal("C23", "GaussianRatio", 130, ("相关高斯的尾概率比", "Correlated Gaussian tail ratio"),
     ("已知第一个量落在极左尾时，第二个量的条件概率趋于多少？", "What is the limiting conditional probability inside a far-left tail?"),
     ("若 x 趋于负无穷且 (y−ρx)/√(1−ρ²) 趋于 a，则 profile(ρ,Φ(x),Φ(y))/Φ(x) 趋于 Φ(a)。",
      "If x tends to negative infinity and (y−ρx)/√(1−ρ²) tends to a, then profile(ρ,Φ(x),Φ(y))/Φ(x) tends to Φ(a)."),
     ("抽离 N² 和比特预算，可供其他高斯检测问题复用。", "A reusable Gaussian detection question independent of the grid and bit budget."),
     ("分母也趋于零。仅有两个概率分别收敛不够。", "The denominator also vanishes. Separate probability limits do not determine the ratio."),
     ("固定任意 0 < ρ < 1，允许符合前提的任意两条实数序列。",
      "Fix any 0 < ρ < 1 and allow every pair of real sequences satisfying the hypotheses."))


plan("", "A B C", "RootJoin",
     ("核对分位数、可达预算和普遍下界能否共同推出最小整数预算的双侧余项。",
      "Check whether calibration and the two budget bounds imply the two-sided remainder for the minimum integer budget."),
     ("B 只需一种方案，C 只需排除低预算。两者均无需刻画最小值。",
      "B needs one scheme. C rules out low budgets. Neither needs to characterize the minimum."),
     ("三项前提能否给出原题的量词次序和最小值？", "Do the three premises recover the original quantifiers and minimum?"),
     ("条件练习。只验收 RootJoin，不能据此把原题标成已证。", "Conditional exercise. RootJoin alone cannot close the original conjecture."))

plan("A", "A1 A2 A3", "CalibrationJoin",
     ("检验连续、严格递增和两端极限能否共同校准每个目标正确率。",
      "Check whether continuity, strict order and endpoint limits calibrate every target reliability."),
     ("各子题只涉及分布函数的一种性质。", "Each child deals with one property of the CDF."),
     ("三条分析性质足够确定 q 吗？", "Do the three analytic properties determine q?"),
     ("条件练习。只检验通向 Calibration 的蕴含。", "Conditional exercise. Verify only the implication to Calibration."))

plan("B", "B1 B2 B3 B4", "AchievabilityJoin",
     ("检查搜索规则、真峰余量、误警和固定码本能否在同一整数预算下满足可达性。",
      "Check whether search rules, hit margin, false alarms and a fixed bank give achievability at the same integer budget."),
     ("误警分支不需处理真峰，真峰分支不需处理竞争者，固定码本仅讨论单帧。",
      "The false-alarm branch omits the true peak, the hit branch omits competitors and bank extraction treats a fixed block."),
     ("四个条件中的码本、选择器、门限和余量能否对齐？", "Can bank, selector, threshold and margins agree across the four premises?"),
     ("条件练习。保留向上取整和最终的整数预算限制。", "Conditional exercise. Keep the ceiling and eventual budget restriction."))

plan("B1", "B11 B12", "RulesJoin",
     ("检验一般选择命题能否适用于两种实际评分。", "Check applicability of finite selection to both score families."),
     ("选择题无需具体评分，可测性题无需处理并列。", "Selection abstracts away the scores. Score measurability ignores ties."),
     ("两类输入和有限索引的条件是否匹配？", "Do both input spaces and finite index types fit the premises?"),
     ("条件练习。编码和解码两种规则都要覆盖。", "Conditional exercise. Cover both encoding and decoding."))

plan("B2", "B21 B22 B23", "TruePeakJoin",
     ("审查码本覆盖、标准化门限和噪声界能否留下统一正余量。",
      "Check whether coverage, normalized threshold and noise control leave a uniform positive margin."),
     ("覆盖只看发射端，门限只做标量比较，噪声界只看固定帧长。", "Coverage omits reception, the margin is scalar, and noise is at a fixed length."),
     ("三个结论在同一 bitsUp 和门限下是否兼容？", "Do the three results agree at a common bitsUp and threshold?"),
     ("条件练习。余量须在选择帧长及选择器之前确定。", "Conditional exercise. Choose the margin before block length and selector."))

plan("C", "C1 C2", "ConverseJoin",
     ("检查逐方案的上界与低预算的严格缺口能否排除可行性。",
      "Check whether the per-scheme bound and strict gap imply infeasibility."),
     ("C1 不处理极限，C2 不处理任何编码器。", "C1 has no limit and C2 has no code."),
     ("对所有方案排除达标时是否保留了等号边界？", "Does the impossibility statement cover the success boundary?"),
     ("条件练习。只验收对任意低预算的不可行性蕴含。", "Conditional exercise. Check only the implication to infeasibility for every low budget."))

plan("C1", "C11 C12 C13", "FiniteBoundJoin",
     ("检查单元比较、有限平均和分区恒等式能否给出共同上界。", "Check whether the cell comparison, finite averaging and partition identities give one bound."),
     ("高斯比较只考虑一个单元，平均命题不含编码器，记账不含比较界。",
      "Comparison treats one cell, averaging has no code and accounting uses no comparison."),
     ("两种索引的基数、概率与归一化能否匹配？", "Do both index counts, probabilities and normalizations agree?"),
     ("条件练习。区分 N² 个格点和 2ᵇ 个消息。", "Conditional exercise. Distinguish N² pairs from 2ᵇ messages."))

plan("C2", "C21 C22 C23", "LowBudgetJoin",
     ("检查单调性、两个分位数的差和相关尾概率比是否共同给出严格缺口。",
      "Check whether monotonicity, quantile separation and the Gaussian tail ratio give the required strict gap."),
     ("单调性不含极限，分位数不含相关联合概率，尾概率比不含预算。", "Monotonicity has no limit, the quantiles are univariate and the tail ratio has no budget."),
     ("下取整处的极限能否约束全部低预算？", "Can the limit at the rounded cutoff control every smaller budget?"),
     ("条件练习。要求每个正 δ 的全部低预算最终严格低于目标。", "Conditional exercise. Cover every low budget eventually and strictly for each positive δ."))

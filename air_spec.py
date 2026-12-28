"""CD-010 · AIR-LLM. Bilingual open statements, proposed splits and proof budgets."""

CASE = "CD-010"
PROJECT = "L-CD-010-AIR-LLM-Calibration"
SOURCE = "formal/AirCalibrationTree.lean"
TARGET = "LCD010_AirCalibration.Conjecture"
CONTEXT = (
    "固定每端 A ≥ 3 根天线，K ≥ A² 个子载波及带宽 B > 0。A 条主径的两端导向矩阵可逆。另两条弱径场幅乘 η，时延为 τ₀ 与 τ₀+d/B。每个校准单元共享一个矩阵并逐子载波选复系数。T = A(A+1)/2。原题比较 T−1 与 T 的最优归一化信道残差平方。先固定一般位置的信道，再在同一小矩形内允许 η > 0、d ≥ 0 独立变化。逆矩阵、展开与秩检验仅用于候选路线。",
    "Fix A ≥ 3 antennas per end, K ≥ A² tones and bandwidth B > 0. Both main steering matrices are invertible. Two extra paths have field amplitudes scaled by η and delays τ₀ and τ₀+d/B. Each calibration unit shares a matrix and has one complex coefficient per tone. T = A(A+1)/2. Compare the optimal normalized squared channel residuals at T−1 and T. For a fixed generic scene allow η > 0 and d ≥ 0 to vary independently on one small rectangle. Inverse expansions and rank tests belong only to the proposed route.")

SPEC = dict(
    slug="air-llm", module="AirCalibration", target=TARGET, path="layers", from_id="mw-v1",
    title=("AIR-LLM 双弱径校准阈值猜想", "A two-path calibration threshold for AIR-LLM"),
    question=("多一个校准单元，能把弱反射造成的误差从二阶降到四阶吗？",
              "Can one more calibration unit turn a quadratic error into a fourth-order error?"),
    summary=("当两条弱反射几乎同时到达，研究射频计算接收机需要多少个校准单元，才能消除最主要的校准误差。",
             "Two weak reflections arrive almost together. How many calibration units must an RF computing receiver use to suppress the leading error?"),
    context=("AIR-LLM 通过无线广播发送模型权重，让接收机在射频域完成矩阵向量乘法。接收机要校准每个子载波的信道，增加校准单元又会消耗能量。假设两条弱反射的方向不同，但到达时间很接近。对于四天线系统，第十个单元能否带来前九个都做不到的改善？",
             "AIR-LLM broadcasts model weights and multiplies them by a local vector in the radio receiver. Correcting each subcarrier costs energy. Suppose two weak reflections arrive from different directions at almost the same time. With four antennas, could a tenth calibration unit change the error scaling beyond what any nine can achieve?"),
    formula="T = A(A+1)/2    E_(T−1) ≍ η²    E_T ≍ η²(η²+d²)",
    claim=("记 A 为每端天线数，η 为弱径的场幅缩放，d = B|Δτ| 为带宽乘两条弱径的时延差。猜想对几乎所有固定的合格信道，当 η 和 d 一同趋于零时，以上两条误差律同时成立。若 d ≤ η，达到 T 时的最优残差平方应为四阶，少一个单元则仍为二阶。",
           "A is the antenna count at each end, η scales the weak field amplitudes and d = B|Δτ| is the delay gap times bandwidth. For almost every fixed admissible scene we conjecture both rates as η and d tend to zero together. When d ≤ η the optimal squared residual should be fourth order at T and second order one unit below."),
    example=dict(
        caption=("先试相邻两档预算 · d ≤ η", "Try neighboring budgets · d ≤ η"),
        columns=[("每端天线", "Antennas"), ("子载波", "Tones"), ("二阶 · T−1", "Order 2 · T−1"), ("四阶 · T", "Order 4 · T")],
        rows=[[3,9,5,6],[4,16,9,10],[8,64,35,36]],
        note=("后两列是校准单元数。表中列出的是猜想预测，未测量模型困惑度或硬件能耗。",
              "The last two columns count calibration units. These are conjectured regimes. The table contains no measured perplexity or energy data.")),
    model=[
        ("优化什么", "Objective",
         "沿用 AIR-LLM 式 (12) 的逐子载波校准，写 Gₖ = H[:,:,k]ᵀ。每个单元有一个全频共享的 A×A 复矩阵 Q_c 和逐子载波复系数 p_ck。E_C = inf Σₖ ‖(Σ_c p_ck Q_c)Gₖ − I‖²_F / (AK)。对每个已知信道允许重新选择全部矩阵和系数。目标是全局下确界，不要求某个算法达到它。",
         "Use AIR-LLM Eq. (12) with Gₖ = H[:,:,k]ᵀ. Each unit has one shared complex A×A matrix Q_c and per-tone complex coefficients p_ck. E_C = inf Σₖ ‖(Σ_c p_ck Q_c)Gₖ − I‖²_F / (AK). Reoptimize all matrices and coefficients for each known channel. No attainment or particular algorithm is required."),
        ("主径与阵列", "Arrays and main paths",
         "固定 A ≥ 3、K ≥ A²、B > 0，fₖ = kB/K，0 ≤ k < K。两端均为远场均匀线阵，忽略波束偏斜。a(u)ⱼ = exp(iπju)/√A，0 ≤ j < A。每径 R = a(u)a(v)ᴴ，u,v ∈ (−1,1)。A 条主径贡献 Σⱼ αⱼ exp(−2πifₖτⱼ)Rⱼ，两端主径导向矩阵均可逆。",
         "Fix A ≥ 3, K ≥ A² and B > 0 with fₖ = kB/K for 0 ≤ k < K. Use far-field uniform linear arrays without beam squint. Set a(u)ⱼ = exp(iπju)/√A for 0 ≤ j < A, and R = a(u)a(v)ᴴ with u,v ∈ (−1,1). The A main paths contribute Σⱼ αⱼ exp(−2πifₖτⱼ)Rⱼ. Both main steering matrices are invertible."),
        ("双弱径", "Two weak paths",
         "在主径上加 η exp(−2πifₖτ₀)[β₁R₁′ + β₂ exp(−2πifₖd/B)R₂′]。所有复增益非零。固定循环前缀内长度小于 K/B 的开区间，所有时延都在其中。允许 d = 0。所有子载波共享这些几何参数。",
         "Add η exp(−2πifₖτ₀)[β₁R₁′ + β₂ exp(−2πifₖd/B)R₂′]. All complex gains are nonzero. Fix a delay interval inside the cyclic prefix, open and shorter than K/B. All delays stay in it. Include d = 0. All tones share this geometry."),
        ("量词与误差阶", "Quantifiers and rates",
         "对方向、基准时延、复增益的实部和虚部使用乘积勒贝格测度。先固定信道。F ≍ S 表示存在正常数 l,u 和小矩形，使所有 0 < η < r、0 ≤ d < t 同时满足 lS ≤ F ≤ uS。常数可依赖固定参数，不可依赖 η 或 d。两条误差律可各用一组常数。",
         "Use product Lebesgue measure on directions, base delays and the real and imaginary parts of gains. Fix the scene first. F ≍ S means lS ≤ F ≤ uS for positive constants l,u throughout a rectangle 0 < η < r, 0 ≤ d < t. Each law may have its own constants depending on the fixed scene, never on η or d."),
    ],
    boundary=("论文表 5 报告了特定场景的模型困惑度。上面的阈值与双弱径是本站提出的研究问题。这里只研究理想高信噪比信道残差，不涵盖硬件噪声或跨多个子载波共享系数的分块模型。单次交替最小二乘失败无法证明所需硬件下界，特殊对称信道上的例外也未必否定几乎处处的命题。",
              "Table 5 in the paper reports perplexity in selected scenes. SNR Quest proposes the two weak paths and this threshold. We study the ideal high-SNR channel residual, excluding hardware noise and shared coefficients across multi-tone blocks. A failed alternating least-squares run cannot establish a hardware lower bound. An isolated symmetric exception may lie in a null set."),
    bridge=("射频计算 × 矩阵扰动 × 超分辨率", "RF computing × matrix perturbation × super-resolution",
            "CD-008 研究微波网络的接线能否实现目标波束。这里的硬件资源是能跨频率复用的校准矩阵。两个相近时延会产生相似的相位序列，因而可以借鉴聚簇 Vandermonde 矩阵和低秩扰动的研究。研究树的逆矩阵路线仍待检验。",
            "CD-008 asks which wiring can realize target beams. Here the resource is the number of calibration matrices shared across tones. Close delays create similar phase sequences, connecting the problem to clustered Vandermonde matrices and low-rank perturbation. The proposed inverse-matrix route remains open."),
    related=[("L-CD-008-MiLAC-Rigidity","formal/milac.html"),
             ("L-FL-001-Microwave-Network-Reflections","formal/index.html")],
    sources=[
        ("Gao, Chen & Englund · AIR-LLM, Eqs. (12)–(13)", "https://arxiv.org/pdf/2610.00465#page=5"),
        ("AIR-LLM · Table 5, perplexity and calibration units", "https://arxiv.org/pdf/2610.00465#page=10"),
        ("Borgmann & Bölcskei · Interpolation-based matrix inversion for MIMO-OFDM", "https://www.mins.ee.ethz.ch/pubs/p/asilomar04b"),
        ("Batenkov et al. · The spectral properties of Vandermonde matrices with clustered nodes", "https://arxiv.org/abs/1909.01927"),
        ("Vu, Chunikhina & Raich · Perturbation expansions for truncated SVD", "https://arxiv.org/abs/2009.07542"),
    ],
)

NODES, SPLITS, GUIDES, POINTS, JOIN_POINTS = [], [], {}, {}, {}


def key(code):
    return CASE + ("-" + code if code else "")


def goal(code, decl, points, title, question, claim, reduction, risk, scope):
    tid = key(code)
    NODES.append(dict(id=tid, target="RT10." + decl if code else TARGET, title=title,
                      claim=claim, reduction=reduction, risk=risk, prerequisites=[]))
    GUIDES[tid] = (question, scope)
    POINTS[tid] = points


def plan(code, children, decl, assembly, hardest, question, scope):
    tid = key(code)
    SPLITS.append(dict(parent=tid, children=[key(c) for c in children.split()],
                       join="RT10." + decl, assembly=assembly, hardest=hardest))
    GUIDES[tid + "-JOIN"] = (question, scope)
    JOIN_POINTS[tid + "-JOIN"] = 0


goal("", "", 500, SPEC["title"], SPEC["question"], SPEC["claim"],
     ("分别研究硬件、局部展开、一般信道的几何性质和抽象逼近误差。四条路线都只是假设性的拆分。",
      "Separate hardware, local expansion, generic geometry and approximation error. Each is a proposed research route."),
     ("要控制所有校准器的最优值、几乎所有信道和整个双参数矩形。",
      "Cover the infimum over all designs, almost every scene and the full two-parameter rectangle."),
     ("验收两个相邻预算下的双侧界。可以绕开整棵子树，直接研究原始目标。",
      "Require both two-sided bounds at neighboring budgets. Direct work on the original objective is welcome."))

goal("A", "Hardware", 150, ("硬件预算与低秩距离", "Hardware cost and rank distance"),
     ("带信道权重的最优误差，和低秩逼近误差能在同一尺度上比较吗？",
      "Can the weighted optimum and low-rank error be compared on a common scale?"),
     ("主径在每个子载波上可逆，原目标与逆信道堆叠矩阵的最佳秩 c 逼近误差平方局部双侧可比，常数对 c 一致。",
      "Require main-path invertibility and a local two-sided comparison with squared rank-c error of the stacked inverses, uniform in c."),
     ("只讨论两个优化指标之间的关系，不预测阈值。", "Compare two objectives without predicting the threshold."),
     ("矩阵求逆可能放大误差，且原残差带有逐子载波权重。", "Inversion can amplify errors and the original residual is weighted per tone."),
     ("针对每个合格信道，覆盖全部非负整数预算及一整个小矩形。",
      "For each admissible scene cover every natural budget on one small rectangle."))

goal("A1", "BudgetEquivalence", 0, ("精确的硬件表示范围", "Exact hardware range"),
     ("给定一组校准矩阵，怎样判断 c 个单元能否精确实现？", "Can c units realize a prescribed collection of corrections?"),
     ("堆叠后的矩阵可由 c 个单元精确表示，当且仅当复秩至多为 c。",
      "Exact realization with c units is equivalent to complex rank at most c after stacking."),
     ("去掉信道与最优化，只讨论两个有限维集合。", "A finite-dimensional set equality without channels or optimization."),
     ("每个单元的矩阵在所有频点共享。", "Each matrix must be shared across every tone."),
     ("练习。两个方向必须使用同一堆叠顺序。", "Practice. Both directions use the same stacking convention."))

goal("A11", "RankCap", 0, ("单元数量给出的秩上限", "Rank cap from unit count"),
     ("任意 c 个单元的输出能有超过 c 个独立方向吗？", "Can c units produce more than c independent directions?"),
     ("对任意设计 w，stack (weight w) 的秩至多为 c。", "For every design w, the rank of stack (weight w) is at most c."),
     ("输入已是合法设计，无需寻找分解。", "Start with a valid design and ignore the reverse construction."),
     ("行索引是一对天线，列索引是子载波。", "Rows index antenna pairs and columns index tones."),
     ("入门练习。只验收复矩阵的秩上界，保留 c = 0。",
      "Starter exercise. Check only the complex rank cap, including c = 0."))

goal("A12", "RankRealization", 0, ("把低秩矩阵装进硬件", "Realizing a low-rank matrix"),
     ("任意秩不超过 c 的矩阵都能写成合法的单元组合吗？", "Can every rank-at-most-c matrix be implemented with c units?"),
     ("给定 X 和秩上界，存在 Design a K c 使堆叠输出恰等于 X。",
      "Given X and its rank cap, seek a Design a K c whose stacked output equals X."),
     ("无需提供信道或调节误差。", "No channel data or error estimates enter."),
     ("目标包含秩严格小于预算的情形。", "Rank can be strictly smaller than the budget."),
     ("练习。只验收精确表示，矩阵可取任意复数值。", "Practice. Require exact realization of arbitrary complex entries."))

goal("A2", "Stable", 100, ("小扰动下的信道稳定性", "Local channel stability"),
     ("弱反射存在时，主径的可逆性还能在所有频点上保持吗？",
      "Does invertibility survive weak reflections on every tone?"),
     ("主径逐频点非奇异，并存在同一小矩形和正的上下界，控制任意矩阵右乘信道后的能量。",
      "Require main-path invertibility and common positive bounds on energy after right multiplication across one small rectangle."),
     ("去掉秩预算和最优化，只考察矩阵族。", "Study the channel family alone, without rank budgets."),
     ("同一信道上的所有子载波都要共享常数。", "The same constants must cover every tone in the fixed scene."),
     ("同时检查主径和含弱反射的信道，允许常数依赖固定的主径条件数。",
      "Cover the baseline and the perturbed channel. Constants may depend on baseline conditioning."))

goal("A21", "MainNonsingular", 0, ("主径矩阵可逆性", "Invertibility of the main paths"),
     ("只有主径时，某个子载波能完全丢掉空间维度吗？", "Can one tone lose a spatial dimension with main paths alone?"),
     ("合格信道的 mainPart 在任一子载波的行列式都非零。", "For every admissible scene the mainPart determinant is nonzero at each tone."),
     ("只有 A 条主径，所有增益与方向都固定。", "Use just A main paths with fixed gains and directions."),
     ("两端的导向矩阵各自可逆，不能假设它们酉或相同。", "Both steering matrices are invertible. Neither unitarity nor equality is given."),
     ("练习。目标是逐频点的非零行列式，无需证明一致条件数界。", "Practice. Target nonzero determinants without a condition-number estimate."))

goal("A22", "ContinuousEcho", 0, ("信道连续性与零幅度", "Continuity and zero amplitude"),
     ("把两条弱径的幅度一起调到零，会留下时延差的影响吗？",
      "When both weak amplitudes vanish, does the gap still affect the channel?"),
     ("信道每个元素对 (η,d) 连续，且 η = 0 时整个响应等于 mainPart。",
      "All entries are continuous in (η,d), and at η = 0 the full response equals mainPart."),
     ("只处理正向模型，没有逆矩阵。", "Only the forward channel enters."),
     ("定义对任意实参数都有意义，不能先限制到 d = 0。", "The definition covers all real arguments, including nonzero d."),
     ("入门练习。验收连续性和正向信道的零幅度等式。", "Starter exercise. Verify continuity and the forward zero-amplitude identity."))

goal("A23", "LocalConditioning", 90, ("有限矩阵族的共同界", "Uniform bounds for finite families"),
     ("有限个连续矩阵在原点可逆，能否共用一个稳定邻域？", "Do finitely many continuous matrices invertible at zero share a stable neighborhood?"),
     ("任意逐项在原点连续且原点非奇异的有限矩阵族，在某个小矩形内满足 Conditioned。",
      "For any finite family continuous entrywise and invertible at the origin, require Conditioned on some small rectangle."),
     ("抽离阵列结构，适用于一般参数化矩阵。", "No array structure is assumed, enabling reuse for other parameterized matrices."),
     ("同时量化任意输入矩阵 Z 和所有子载波。", "Both all input matrices Z and all tones are quantified."),
     ("需给出非零行列式及右乘能量的两个正常数，保留时延上端约束。", "Include nonzero determinants, two positive energy constants and the upper delay constraint."))

goal("A3", "FixedComparison", 100, ("固定信道的加权误差", "Weighted loss for one channel"),
     ("已知信道的能量上下界，能把它传递给两个最优值吗？", "Do energy bounds transfer to the two optimal values?"),
     ("给定预算表示等价性和 Conditioned，AK 倍原始最优误差夹在 l 和 u 倍的逆矩阵逼近误差之间。",
      "Given budget equivalence and Conditioned, bound AK times the optimum between l and u times the inverse approximation error."),
     ("只看一个固定信道与一个整数预算。", "Work with one channel and one integer budget."),
     ("两个下确界都未预设取到，原始误差另有 AK 归一化。", "Neither infimum is assumed attained and the original loss is normalized by AK."),
     ("保留 BudgetEquivalence 前提和逐频点右乘顺序。", "Keep the BudgetEquivalence premise and right multiplication on each tone."))


goal("B", "Expansion", 150, ("双参数展开余项", "Two-parameter remainder"),
     ("时延差和幅度以不同速度减小时，局部展开能同时多准确？", "Can one local error bound cover unequal rates of decay?"),
     ("给定主径非奇异性，逆信道保留常数、η、η² 和 ηd 项后，余项平方和为 O(η²(η²+d²)²)。",
      "Given main-path invertibility, the inverse expansion through constant, η, η² and ηd terms has squared remainder O(η²(η²+d²)²)."),
     ("只研究函数逼近，完全移除硬件预算。", "Study function approximation without hardware constraints."),
     ("η 可以远小于 d，仅限制 η 和 d 同阶会漏掉合法路径。", "η may be much smaller than d. Comparable rates miss valid paths."),
     ("全部展开系数由原点的实参数导数定义，需保留统一余项常数。",
      "All coefficients are real-parameter derivatives at the origin. Use one remainder constant across the rectangle."))

goal("B1", "SmoothModel", 0, ("逆响应的三阶光滑性", "Smoothness of inverse responses"),
     ("逆信道在零扰动处可以做几阶微分？", "How smooth is the inverse channel at zero perturbation?"),
     ("假设主径非奇异，逆信道的每个复数元素在原点满足实参数三阶连续可微。",
      "Assuming main-path invertibility, each complex inverse entry is three times continuously differentiable at the origin over ℝ."),
     ("不需要算出任何导数值。", "No explicit derivative values are required."),
     ("矩阵求逆仅在非奇异点附近使用，参数为两个实数。", "Inversion is local to a nonsingular point, with two real parameters."),
     ("练习。只验收 SmoothModel 的条件命题。", "Practice. Verify only the conditional SmoothModel target."))

goal("B11", "SmoothChannel", 0, ("单个信道元素的光滑性", "Smoothness of one channel entry"),
     ("每个复指数路径叠加后，信道元素是否仍然三阶光滑？", "Are forward entries still smooth after summing all paths?"),
     ("对所有天线索引和子载波，正向信道元素在原点满足 Smooth。", "Every forward channel entry on every tone satisfies Smooth at the origin."),
     ("只涉及有限求和、乘法和复指数。", "Only finite sums, products and complex exponentials enter."),
     ("两个微分变量是实数，函数值是复数。", "The two inputs are real and the output is complex."),
     ("练习。用给定 Smooth 定义，不要求接收端有可逆性。", "Practice. Keep the stated Smooth definition without requiring invertibility."))

goal("B12", "SmoothInverse", 0, ("光滑矩阵的局部求逆", "Local smooth inversion"),
     ("可逆点附近求逆会失去三阶光滑性吗？", "Does local inversion preserve third-order smoothness?"),
     ("任意原点可逆且逐项三阶光滑的复矩阵族，其逆在原点也逐项三阶光滑。",
      "If the origin is invertible and every entry is smooth to order three there, require the same for every inverse entry."),
     ("只研究一个一般方阵，不包含无线信道假设。", "Study a single general square matrix family without wireless assumptions."),
     ("非奇异性只在原点给定。", "Nonsingularity is supplied only at the origin."),
     ("练习。对所有矩阵尺寸使用同一实参数定义。", "Practice. Use the real-parameter definition in every matrix size."))

goal("B2", "ZeroSlice", 0, ("零幅度时的逆信道", "Inverse at zero amplitude"),
     ("当 η = 0 时，改变 d 会改变待逼近的逆矩阵吗？",
      "At η = 0, can changing d affect the stacked inverse?"),
     ("对所有实数 d，model K B s 0 d = model K B s 0 0。", "For each real d require model K B s 0 d = model K B s 0 0."),
     ("单一矩阵等式，独立于光滑性和秩。", "A single matrix identity independent of smoothness and rank."),
     ("这里比较 Lean 定义的全域逆函数，不假设矩阵可逆。", "Compare Lean’s total inverse functions without assuming invertibility."),
     ("入门练习。只验收整个堆叠矩阵的等式。", "Starter exercise. Check just the full stacked matrix identity."))

goal("B3", "ScalarTaylor", 110, ("单个复函数的双参数余项", "A scalar two-variable remainder"),
     ("若 η = 0 时函数恒定，余项界能保留幅度因子吗？",
      "Can the remainder retain an amplitude factor for a function constant at η = 0?"),
     ("任意满足 Smooth 和零幅度恒等式的复值函数，都满足 ScalarControl 中的统一平方余项界。",
      "For any smooth complex-valued function constant on the zero-amplitude line, require the uniform squared remainder bound in ScalarControl."),
     ("无需矩阵、阵列或高阶秩。", "Work with just one scalar function."),
     ("每个点都要共享 M，特别是 d 大于 η 时。", "A single M must work even when d dominates η."),
     ("保留 η² 项中的二分之一和混合项的求导次序。", "Retain the half factor in the quadratic term and the stated derivative order in the mixed term."))

goal("B4", "FiniteAggregation", 0, ("合并逐元素的误差界", "Aggregating entry bounds"),
     ("每个元素都有自己的有效邻域，能给整块矩阵一个共同界吗？",
      "Can separate entrywise neighborhoods give a bound for the full matrix?"),
     ("有限堆叠矩阵的每个元素满足 ScalarControl 时，整块矩阵满足 ExpansionBound。",
      "If each entry has ScalarControl, require ExpansionBound for the finite stack."),
     ("把所有微分细节作为已给条件，只处理量词和有限求和。", "Take the derivative estimates as given and handle quantifiers and finite sums."),
     ("输入常数与邻域可以因元素而异。", "The input constants and radii may vary across entries."),
     ("练习。需同时选出正半径和有限正常数，包括空索引情形。", "Practice. Choose positive radii and a finite positive constant, including empty index sets."))


goal("C", "Geometry", 200, ("一般信道的秩与独立性", "Rank and independence in generic scenes"),
     ("哪些额外方向会在微弱反射出现时进入逆信道？", "Which new directions enter the inverse channel under weak reflections?"),
     ("对几乎所有合格信道，同时检验基准秩、联合列空间上限、一阶分块秩增长与二阶可区分性。",
      "Require baseline rank, a joint column cap, first-order block growth and second-order distinguishability in almost every admissible scene."),
     ("仅研究原点的系数矩阵，没有误差下确界。", "Study coefficient matrices at zero without optimizing any loss."),
     ("四项性质必须同时适用于同一个固定场景。", "The four properties must hold in the same fixed scene."),
     ("这是候选几何条件。若其中某项失败，原题仍可另寻路线。",
      "These are proposed geometric conditions. A failed condition leaves alternative routes to the root open."))

goal("C1", "BaseRank", 120, ("主径逆响应的秩", "Rank of the baseline inverse"),
     ("没有弱径时，全部频点的逆信道共有多少个独立方向？",
      "How many independent inverse directions remain across tones without weak paths?"),
     ("几乎所有合格场景的零扰动逆信道堆叠矩阵秩恰为 A。", "The unperturbed inverse stack has rank exactly A in almost every admissible scene."),
     ("只看常数项，无需求导。", "Only the constant term enters. No derivatives are required."),
     ("单个频点可逆与所有频点堆叠后的秩是两个不同的条件。", "Per-tone invertibility and rank across tones are separate conditions."),
     ("目标是精确的复秩等式和原参数空间上的几乎处处量词。", "Require exact complex rank under the original almost-everywhere quantifier."))

goal("C11", "DelayRank", 80, ("不同主径时延的相位秩", "Phase rank of distinct delays"),
     ("不同的主径时延会产生线性独立的跨频率序列吗？", "Do distinct path delays produce linearly independent tone sequences?"),
     ("给定互不相同且位于无混叠区间的 A 个时延，相位矩阵 temporal 的秩为 A。",
      "For A distinct delays in the admissible interval, the temporal phase matrix has rank A."),
     ("只处理时延和频率，不接触复增益或空间方向。", "Only delays and frequencies enter. Ignore gains and spatial directions."),
     ("时延的区间长度必须严格小于 K/B。", "The delay interval must be strictly shorter than K/B."),
     ("固定任意合格的时延向量，覆盖全部 K 个频点。", "Use arbitrary admissible distinct delays and the entire set of K tones."))

goal("C12", "AtomRank", 70, ("空间基矩阵的独立性", "Independence of spatial factors"),
     ("两端阵列都可逆时，空间矩阵展平后的列是否仍独立？",
      "With two invertible arrays, are the flattened spatial factors independent?"),
     ("对任意可逆复方阵 U,V 和一组非零复增益，atoms U V g 的秩为 A。",
      "For invertible complex matrices U,V and nonzero gains, require rank A for atoms U V g."),
     ("抽出空间代数，不需要时延、子载波或概率。", "Spatial algebra alone, without delay, frequency or probability."),
     ("左边涉及 V 的共轭转置，不能换成普通转置。", "Use the conjugate transpose of V on the left."),
     ("任意可逆方阵均须覆盖，不能只检查正交阵列。", "Include arbitrary invertible matrices, well beyond orthogonal arrays."))

goal("C13", "BaselineProduct", 80, ("零扰动的时空分离", "Space and frequency at baseline"),
     ("能把整个基准逆矩阵写成空间因子与频率因子的乘积吗？", "Does a spatial factor times a frequency factor reproduce the baseline stack?"),
     ("对每个合格信道，model K B s 0 0 等于规定的 atoms 与 temporal 的乘积。",
      "For each admissible scene, model K B s 0 0 equals the prescribed product of atoms and temporal."),
     ("只验收矩阵恒等式，时延允许重复。", "Only a matrix identity is at stake. Delays may repeat."),
     ("逆信道的相位符号、左右因子顺序和天线索引都必须保持一致。", "Keep the inverse phase sign, factor order and antenna indices aligned."),
     ("不需要证明两个因子的秩。", "No rank statements about the two factors are required."))

goal("C14", "DistinctDelays", 0, ("重合主径时延的测度", "Measure of coincident main delays"),
     ("在全部自由参数中，恰好相同的主径时延占多大范围？", "How frequent are exact main-delay ties in the full parameter space?"),
     ("在 Scene a 的乘积勒贝格测度下，主径时延映射几乎处处单射。",
      "Under product Lebesgue measure on Scene a, main-path delays are injective almost everywhere."),
     ("只研究实数坐标相等的集合，完全不涉及信道矩阵。", "Study coincidences of real coordinates without using a channel matrix."),
     ("系数空间不是有限概率空间。不要将两条弱径也强制分离。", "The ambient measure is infinite. Weak rays may still share a delay."),
     ("练习。只比较主径索引，保留完整场景的测度。", "Practice. Compare only main-path indices under the full scene measure."))

goal("C2", "SharedColumns", 140, ("一阶联合列空间", "First-order column space"),
     ("主径基准和幅度导数合在一起，能否放进 T 个空间方向？", "Can T spatial directions contain the baseline and its amplitude derivative?"),
     ("令 X₀ = F(0,0)、X₁ = ∂ηF(0,0)，要求横向拼接 [X₀ X₁] 的秩几乎处处至多为 T。",
      "With X₀ = F(0,0) and X₁ = ∂ηF(0,0), require rank [X₀ X₁] ≤ T almost everywhere."),
     ("只检验列空间的上限，不需要判定等号。", "Only an upper bound on the combined column space is requested."),
     ("两个导向阵列一般不同，慎用互易或对称假设。", "The steering matrices generally differ. No symmetry hypothesis is given."),
     ("只验收无线模型中的 ColumnCap，T = A(A+1)/2。", "Verify the wireless ColumnCap statement with T = A(A+1)/2."))

goal("C3", "FirstGrowth", 160, ("一阶分块矩阵的秩增长", "First-order block rank growth"),
     ("出现小反射时，一阶项能带来多少独立的变化？", "How many independent changes can the first-order term supply?"),
     ("分块矩阵 [[X₀,X₁],[0,X₀]] 的复秩几乎处处至少为 A+T。",
      "For almost every admissible scene the complex rank of [[X₀,X₁],[0,X₀]] is at least A+T."),
     ("只看基准和一阶导数，没有二阶余项。", "Only the baseline and first derivative enter, without second-order remainders."),
     ("不同频点来自同一批路径，不能把矩阵元素当作独立随机数。", "Tones share paths. Matrix entries are not independent random samples."),
     ("目标为分块秩的下界，样本上观察到的数值秩不能替代它。", "The target is a block-rank lower bound. Numerical rank on samples is insufficient."))

goal("C4", "TwoDirections", 200, ("二阶项与时延项的可区分性", "Separating curvature from delay"),
     ("消除低阶干扰后，幅度曲率和时延变化还能区分吗？", "Can curvature and delay be distinguished after suppressing lower-order effects?"),
     ("对几乎所有合格场景，存在两个合格的线性读出，作用于 η² 和 ηd 的系数后，二阶行列式非零。",
      "In almost every admissible scene, two eligible linear probes on the η² and ηd coefficients have nonzero two-by-two determinant."),
     ("检验有限维系数的可区分性，不优化任何校准器。", "Test distinguishability of finite coefficient matrices without optimizing a calibrator."),
     ("两个读出都要满足 Eligible，复线性配对不取共轭。", "Both probes must satisfy Eligible. The complex-linear pairing uses no conjugation."),
     ("高难度。原题未假设这些读出存在。这里只检验候选证书本身。",
      "Advanced. The original problem does not assume these probes exist. This target checks just the proposed certificate."))


goal("D", "Approximation", 200, ("抽象低秩逼近的误差阶", "Rates for low-rank approximation"),
     ("满足给定展开与几何条件的矩阵族，会在相邻秩预算下出现不同的误差阶吗？",
      "For a family with the stated expansion and geometry, do neighboring rank budgets have different error orders?"),
     ("给定 ExpansionBound 和 Shape，最佳逼近误差平方在 T−1 时与 η² 可比，在 T 时与 η²(η²+d²) 可比。",
      "Given ExpansionBound and Shape, compare the squared best errors at T−1 and T to η² and η²(η²+d²) respectively."),
     ("只给抽象矩阵族，不需要物理参数或几乎处处论证。", "An abstract family with no channel parameters or almost-everywhere argument."),
     ("即使逼近矩阵依赖 η,d，其最优误差也必须满足同一矩形内的界。", "Approximants may depend on η,d while the bounds must be uniform over the rectangle."),
     ("可复用目标。只验收抽象条件下的逼近界，原题还需验证条件与信道加权。", "Reusable target. The original question still requires the hypotheses and the weighted objective."))

goal("D1", "BothUpper", 100, ("两档预算的可达上界", "Upper bounds for both budgets"),
     ("有了列空间上限，能同时控制两档硬件预算的逼近误差吗？", "Does a cap on column space provide both approximation upper bounds?"),
     ("给定展开余项、基准秩和 ColumnCap，T−1 与 T 的秩约束距离平方分别至多为两种目标尺度的常数倍。",
      "With the remainder, baseline rank and ColumnCap, bound both squared rank-constrained distances above at their predicted scales."),
     ("上界不使用一阶增长或二阶读出的存在性。", "The statement uses neither block growth nor second-order probes."),
     ("每个频点单独选一个低秩子空间不符合堆叠秩预算。", "The rank cap applies to the full stack, across all tones."),
     ("同时覆盖 T−1 和 T 两个预算，不要求证明最优性下界。", "Cover T−1 and T together, with no optimality lower bound."))

goal("D2", "BelowLower", 160, ("少一个单元的误差下限", "Lower bound one unit short"),
     ("如果秩预算只有 T−1，能否消掉所有一阶变化？", "Can rank T−1 remove every first-order change?"),
     ("给定基准秩、展开界及 BlockGrowth，秩 T−1 的最佳误差平方至少为某个正常数乘 η²。",
      "With baseline rank, the expansion bound and BlockGrowth, bound the best squared error at T−1 below by a positive multiple of η²."),
     ("只排除一个预算下的过小误差，无需考察 T。", "Rule out excessive accuracy at a single smaller budget."),
     ("要覆盖所有随 (η,d) 变化的秩受限矩阵。", "Allow arbitrary rank-constrained matrices that change with the parameters."),
     ("抽象矩阵题。不能加入任何特定阵列几何条件。", "Abstract matrix problem. No extra array geometry assumptions are permitted."))

goal("D3", "ProbeBound", 0, ("两个读出的定量分离", "Quantitative probe separation"),
     ("两个读出线性独立时，是否存在共同的正下界？", "Do two independent readouts admit a common positive bound?"),
     ("从 Visible 到 Separated，要求对所有实数 x,y 同时成立的正二次型下界。",
      "From Visible require Separated, a positive quadratic lower bound valid simultaneously for all real x,y."),
     ("只考虑两个读出的数值，不处理实际信道或极限。", "Work solely with two readouts, without the physical channel or limits."),
     ("信号读出为复数，组合系数为实数。", "The outputs are complex and the mixing coefficients are real."),
     ("练习。两个见证都要保留 Eligible 的条件。", "Practice. Retain the eligibility of both witnesses."))

goal("D4", "AtLower", 200, ("达到阈值后的误差下限", "Lower bound at the threshold"),
     ("达到 T 个方向后，还能同时消除两个更小的扰动吗？", "After reaching T directions, can both remaining perturbations disappear?"),
     ("给定展开、三个秩条件和定量分离，秩 T 的最优误差平方至少为 η²(η²+d²) 的正常数倍。",
      "Given the expansion, three rank conditions and separation, bound the optimal squared rank-T error below by a positive multiple of η²(η²+d²)."),
     ("直接给定有限维分离条件，去掉所有信道与概率论证。", "Finite-dimensional separation is supplied. Channel and probability arguments are absent."),
     ("近似子空间可以转动，不能只考虑与原点相同的列空间。", "The approximating subspace may rotate with the parameters."),
     ("高难度。结论须覆盖 d = 0 和所有非负的小 d，且常数不随 η,d 变化。",
      "Advanced. Cover d = 0 and all other sufficiently small nonnegative d with constants independent of both parameters."))


plan("", "A B C D", "RootJoin",
     ("核对硬件比较、展开、几何和抽象逼近能否在同一场景、同一模型下给出两个误差阶。",
      "Check that hardware, expansion, geometry and approximation cover both rates in the same scene and model."),
     ("A 不找阈值，B 不做优化，C 只检验系数，D 预先给出展开和几何条件。",
      "A omits the threshold, B omits optimization, C handles coefficients and D assumes the expansion and geometry."),
     ("四个研究目标是否足以推出原题？", "Do the four targets suffice for the original conjecture?"),
     ("条件练习。不要把主径非奇异性或几何条件另加为原题假设。", "Conditional exercise. Add no extra nonsingularity or geometry premises to the root."))

plan("A", "A1 A2 A3", "HardwareJoin",
     ("检查精确表示、邻域稳定和固定信道比较能否对全部预算衔接。", "Check that representation, stability and fixed comparison agree for every budget."),
     ("表示不涉及信道，稳定不涉及秩，单点比较已给定界。", "Representation ignores the channel, stability ignores rank and pointwise comparison takes bounds as given."),
     ("两个优化问题能否使用同一矩形内的共同常数？", "Can both objectives share constants throughout the same rectangle?"),
     ("条件练习。结论还包含 MainNonsingular。", "Conditional exercise. Include MainNonsingular in the conclusion."))

plan("A1", "A11 A12", "BudgetJoin",
     ("合并秩上限和逆向实现两个方向。", "Check both directions of the rank characterization."),
     ("A11 只取已有设计，A12 只取满足秩界的矩阵。", "A11 starts with a design and A12 with a matrix under a rank cap."),
     ("两个方向覆盖同一批复矩阵吗？", "Do both directions cover the same complex matrices?"),
     ("条件练习。只检查等价命题的衔接。", "Conditional exercise. Verify only the equivalence from both premises."))

plan("A2", "A21 A22 A23", "StabilityJoin",
     ("核对基准可逆性、正向连续性和局部界的参数是否一致。", "Check parameters across baseline invertibility, forward continuity and local control."),
     ("前两项限于原点或正向模型，第三项给定一般矩阵的原点条件。", "The first two handle baseline or forward quantities. The third assumes pointwise hypotheses."),
     ("三个结论能否给出每个合格场景的稳定性？", "Can the three premises supply stability in each admissible scene?"),
     ("条件练习。保留各子载波共用的常数。", "Conditional exercise. Keep the constants common to all tones."))

plan("B", "B1 B2 B3 B4", "ExpansionJoin",
     ("检查光滑性、零幅度切片、标量余项和有限聚合能否覆盖整个矩阵族。",
      "Combine smoothness, the zero slice, a scalar estimate and aggregation for the full matrix family."),
     ("微分和有限求和分别处理，标量估计无需逆矩阵。", "Differentiation and aggregation are separate. The scalar problem contains no inverse."),
     ("各元素的条件能否同时成立并给出统一余项？", "Can the entrywise conditions deliver one uniform remainder?"),
     ("条件练习。MainNonsingular 是本分支的显式前提。", "Conditional exercise. MainNonsingular is an explicit premise here."))

plan("B1", "B11 B12", "SmoothJoin",
     ("核对正向信道和局部求逆条件。", "Check forward smoothness against the hypotheses for local inversion."),
     ("一题只含具体正向模型，另一题只含一般求逆。", "One target has the forward channel and the other a generic inverse."),
     ("原点可逆的前提是否适用于每一频点？", "Does invertibility at zero apply on every tone?"),
     ("条件练习。保留复值函数的两个实参数。", "Conditional exercise. Keep both real inputs to complex functions."))

plan("C", "C1 C2 C3 C4", "GeometryJoin",
     ("检查四个几乎处处的性质能否在同一场景中成立。", "Check whether all four generic properties coexist in the same scene."),
     ("秩上限、一阶增长和二阶读出分别需要不同的系数信息。", "The rank cap, block growth and second-order probes need different coefficient information."),
     ("四个性质的零测例外能否统一处理？", "Can the exceptional sets be handled together?"),
     ("条件练习。固定 A、K、B 和时延区间后再处理几乎处处。", "Conditional exercise. Fix A, K, B and the delay interval before the measure quantifier."))

plan("C1", "C11 C12 C13 C14", "BaseJoin",
     ("核对时间相位、空间因子、矩阵乘积和时延例外四项前提。", "Check the temporal, spatial, product and exceptional-set premises together."),
     ("各子题分别处理时域、空域、恒等式或测度，均不要求基准秩结论。", "Each child handles frequency, space, an identity or measure separately."),
     ("矩阵乘积在几乎所有合格场景中的秩能否精确确定？", "Do the premises determine the exact product rank in almost every admissible scene?"),
     ("条件练习。须区分矩阵乘积的两个方向和维数。", "Conditional exercise. Keep the order and dimensions of the product."))

plan("D", "D1 D2 D3 D4", "ApproximationJoin",
     ("检查两项上界、两个预算的下界和探针定量分离能否给出共同的双侧尺度。",
      "Check both upper bounds, the two lower bounds and probe separation against the two-sided scales."),
     ("每个下界只处理一个预算，上界不需分离，定量分离不含极限。", "Each lower bound treats one budget. The upper bounds omit separation, and probe separation omits limits."),
     ("各自成立的矩形和常数能否满足 Comparable？", "Can the separate rectangles and constants meet Comparable?"),
     ("条件练习。两个误差阶均须保留 d = 0。", "Conditional exercise. Retain d = 0 in both rates."))

"""Public Lean targets. All descriptions, cards and agent briefs refer to the same definitions."""

TARGETS = {
    "CD-004": dict(
        slug="chains", module="ChainGap", target="CD004.Conjecture",
        path="beams", from_id="CD-003",
        title=("多扇区接收的额外射频链猜想", "Extra RF chains for separated sectors"),
        question=("同样的覆盖宽度，分成两段要多几条射频链？",
                  "How many extra RF chains does a gap cost?"),
        summary=("总覆盖宽度不变，两个扇区越分越远。为保证每个方向的信噪比，额外射频链数会翻倍吗？",
                 "With the same total coverage, can separating two sectors double the extra RF chains needed for a worst-direction SNR guarantee?"),
        context=("一副固定阵列服务两条街道。把两条街道的覆盖宽度相加，能否直接用一条连续街道的预算？关心的是最难覆盖的方向，因为它决定了接收机能否满足链路预算。",
                 "A fixed array serves two streets. Can the receiver be sized as if their combined coverage were one continuous sector? The weakest direction determines whether the link budget holds."),
        formula="(K − M) / (ln M)² → (1 + 2ν − ν²) / (2π²)",
        claim=("当 m 趋于无穷，间隔序列满足 ln(1+gₘ) / ln M → ν，猜想最少链数 K 满足上式。ν 取 0 到 1。连续覆盖对应 ν = 0，按 M 的固定正比例分开对应 ν = 1。翻倍指 K − M 的主项。",
               "As m grows, suppose ln(1+gₘ) / ln M tends to ν in [0,1]. The conjecture predicts the displayed limit for the minimum K. Continuous coverage has ν = 0. A gap proportional to M has ν = 1. The doubling concerns the leading term of K − M."),
        model=[
            ("理想接收机", "Receiver",
             "已校准等幅均匀线阵，窄带远场单径，白噪声。m 为正整数，阵元数 N = 4m，总宽 M = 2m。归一化导向向量 aⱼ(t) = exp(2πijt/N) / √N，j 从 0 到 N−1。",
             "Calibrated equal-amplitude uniform linear array, narrowband far-field single path and white noise. For integer m ≥ 1, N = 4m sensors and M = 2m total width. Unit steering vector aⱼ(t) = exp(2πijt/N) / √N for j = 0,…,N−1."),
            ("连续覆盖", "Continuous coverage",
             "t 以 DFT 栅格间距为单位，遍历 [−½, m−½] 和 [m+gₘ−½, 2m+gₘ−½] 的并集。间隔 gₘ 是 0 到 m 之间的整数。区间包含所有实数方向和两个端点。",
             "Measure t in DFT bins over [−½, m−½] ∪ [m+gₘ−½, 2m+gₘ−½]. The integer gap satisfies 0 ≤ gₘ ≤ m. Include all real directions and both ends of each interval."),
            ("最少链数", "Minimum chain count",
             "前端选定 K 个任意复权波束，形成固定子空间 V。后端可按实际方向调整。对每个 t 都要求 dist(a(t), V)² ≤ 1/M，即相对全数字接收的信噪比损失至多 1/M。K 取能满足要求的最小整数。",
             "Choose K arbitrary complex beams before observing the direction. Their span V is fixed. Digital weights can adapt to t. Minimize K subject to dist(a(t), V)² ≤ 1/M for every covered t, bounding relative SNR loss against fully digital reception."),
        ],
        boundary=("固定百分比损失、只测整数方向或用平均增益都会改变命题。单个有限阵列的误差无法判定这个极限。",
                  "A fixed percentage tolerance, an integer-only grid or an average-gain criterion changes the question. One finite array cannot decide the limit."),
        bridge=("阵列信号处理 × 算子谱理论", "Array processing × spectral theory",
                "CD-003 固定接收路数，研究哪些方向决定性能。这里固定逐方向性能门槛，反过来问最少需要多少路。多频带逼近中的维数界有机会在两个问题间复用。",
                "CD-003 fixes the output count and asks which directions determine performance. Here a uniform performance target sets the required dimension. Bounds for multiband approximation could be useful across both questions."),
        related=[("FL-005", "formal/edges.html"), ("CD-003", "discovery/three.html"), ("CD-002", "discovery/sector.html")],
        sources=[
            ("RF Chain Count to Mitigate Beam Split in Wideband Hybrid Arrays", "https://arxiv.org/abs/2610.05876"),
            ("ROAST · Rapid Orthogonal Approximate Slepian Transform", "https://arxiv.org/abs/1712.04613"),
            ("Multiband signal approximations · Zhu & Wakin", "https://arxiv.org/abs/1507.00029"),
        ],
    ),
    "CD-005": dict(
        slug="sampling", module="BitBudget", target="CD005.Conjecture",
        path="recovery", from_id="error-sensing-v2",
        title=("有限精度采样的相变猜想", "A phase transition in finite-precision sampling"),
        question=("带宽只变一点，最优采样点数会跃升到三倍吗？",
                  "Can a small bandwidth change triple the optimal sample count?"),
        summary=("总比特预算固定。信号带宽刚越过临界值时，最优设计会从少量高精度样本跳到大量低精度样本吗？",
                 "Under one bit budget, could a small increase in bandwidth switch the best design from a short high-precision record to a long low-precision one?"),
        context=("采集器只能保存 C 比特。多记几个时刻，就得少给每个时刻几位。用这些残差样本恢复信号中心值时，最坏误差最小的方案会怎样随带宽变化？",
                 "A recorder stores C bits. Keeping more instants leaves fewer bits for each one. How does bandwidth change the best way to recover the signal value at time zero from residual samples?"),
        formula="0.02650 < s₀ < 0.02651   ·   2.9 < b/a < 3.1",
        claim=("猜想存在临界半宽 s₀π。令 S 为最优样本数，B 为每点位数。先让预算 C 增大，再让 s 从两侧趋近 s₀。窄带侧 (S/√C, B/√C) 趋向 (a, 1/a)，宽带侧趋向 (b, 1/b)，a、b 均为正。所有并列最优方案都应满足同一侧的极限。跳变指最优分配。",
               "Conjecture a critical half-width s₀π. Let S and B be the optimal sample count and bits per sample. First increase C at fixed s, then approach s₀ from each side. The pair (S/√C, B/√C) should approach (a, 1/a) from below and (b, 1/b) from above, with a,b positive. All tied optima must obey the same one-sided limits. The jump is in allocation."),
        model=[
            ("信号与目标", "Signal and target",
             "采样间隔为 1，0 < s < 1/8。实信号的正频带 I = [(1/8−s)π, (1/8+s)π]，负频带共轭对称，带外为零。正频谱 F 满足 ∫_I |F(ω)|² dω / π ≤ 1。目标 f(0) = ∫_I Re F(ω) dω / π。",
             "Sampling interval 1 and 0 < s < 1/8. The real signal has positive band I = [(1/8−s)π, (1/8+s)π], a conjugate-reflected negative band and zero spectrum elsewhere. Require ∫_I |F(ω)|² dω / π ≤ 1. Recover f(0) = ∫_I Re F(ω) dω / π."),
            ("实际观测", "Observations",
             "每个整数时刻 j 取 f(j) 减去长度 1/16 的居中单元均值。其频域乘子 q(ω) = 1 − sin(ω/32)/(ω/32)。将残差除以 √(∫_I q² dω / π)，全体输入共用该频带的固定增益。无附加模拟噪声。",
             "At each integer j subtract the mean on a centered cell of length 1/16 from f(j). The multiplier is q(ω) = 1 − sin(ω/32)/(ω/32). Divide by √(∫_I q² dω / π), fixed by the band for every input. No added analog noise."),
            ("数字码", "Quantizer",
             "每个样本用 B ≥ 1 位，等分 [−1,1] 为 2ᴮ−1 个格，中心格关于 0 对称，保留一个不用的码字。内边界归右侧格，最后一格包含 1。解码器仅见数字码及公开参数。",
             "Use B ≥ 1 bits per sample and 2ᴮ−1 equal bins on [−1,1] with a zero-centered bin. One codeword is unused. Internal boundaries belong to the bin on the right. The last includes 1. Only codes and public parameters reach the decoder."),
            ("最优的含义", "Optimality",
             "取 j = −n,…,n，n ≥ 0，S = 2n+1。对每种满足 SB ≤ C 的整数分配，在所有确定性解码器中取最坏绝对误差的下确界。使该值最小的分配全部计入。",
             "Take j = −n,…,n with n ≥ 0, so S = 2n+1. For each integer allocation with SB ≤ C, take the infimum of the worst absolute error over all deterministic decoders. Keep every allocation minimizing that value."),
        ],
        boundary=("数值区间是猜想的可检验目标。有限预算的切换点可以不同。本题单独规定频带、单位能量球和量化器，未对原论文定理 3 作出裁决。",
                  "The intervals specify a conjectured target. Finite budgets may switch elsewhere. This model fixes its own band, energy ball and quantizer. It makes no claim about Theorem 3 of Error Sensing."),
        bridge=("信号恢复 × 随机矩阵与势论", "Signal recovery × random matrices and potential theory",
                "SP-001 和 SP-002 问哪些信号会留下相同数据。这里问怎样分配采集资源以减小这种歧义。随机矩阵中随参数突变的最优分布提供了类比。量化格与同码信号的定义也值得和 FL-003 对照。",
                "SP-001 and SP-002 ask which signals can look identical. This question asks how to allocate acquisition resources to reduce ambiguity. Parameter-driven changes of equilibrium distributions offer a mathematical analogy. Compare the quantizer and collision definitions with FL-003."),
        related=[("FL-005", "formal/edges.html"), ("SP-001", "signal/index.html"), ("SP-002", "signal/energy.html"), ("FL-003", "formal/sensing.html")],
        sources=[
            ("Error Sensing · Theorem 3", "https://eurasip.org/Proceedings/Eusipco/Eusipco2026/pdfs/0002636.pdf#page=4"),
            ("Sharp Rates for Optimal Recovery of Bandlimited Functions from Localized Oversampling", "https://arxiv.org/abs/2611.11461"),
            ("Thinning the circular unitary ensemble · Charlier & Claeys", "https://arxiv.org/abs/1604.08399"),
        ],
    ),
}


def links(key):
    spec = TARGETS[key]
    stem = "formal/" + spec["slug"]
    return dict(id=key, kind="lean_conjecture", status="open_conjecture", points=0,
                page=stem+".html", manifest=stem+".json", join=stem+".txt",
                statement="formal/"+spec["module"]+".lean", target=spec["target"])


def briefs():
    return {key: dict(path=t["path"], from_id=t["from_id"], title=t["title"], summary=t["summary"],
                      status=("开放猜想 · Lean 命题", "Open conjecture · Lean statement"))
            for key,t in TARGETS.items()}

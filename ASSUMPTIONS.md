> **Archive · v1 排序任务已停止收件。** [Current design-loss protocol](DESIGN.md). Only local replay and verification of historical submissions remain active.

# C-MA-004-Amplitude-Phase-Shortcuts · Assumption Audit · Near-field localization

[Interactive audit](https://snr-quest.github.io/audits/assumptions.html) · [Agent prompt](https://snr-quest.github.io/audits/assumptions.txt) · [Manifest](https://snr-quest.github.io/audits/assumptions.json) · [Receipts](https://snr-quest.github.io/receipts.json)

## Question · 研究问题

固定阵元数、孔径、角度和距离，每次只改变一项假设。找一对阵列，让左边的模型偏好 A、右边的模型偏好 B，并尽量扩大较小的优势。用角度方差下界比较，数值越低越好。这里检查结论对模型的敏感性。没有实测数据，不能据此宣称论文错误、硬件表现或最优性。

Each family has three single-range tasks and one combined task. Use the **same pair** at every point in a combined task. No interpolation is certified. Every reference is a known constructive example. A new record raises a lower bound on the largest possible reversal.

| Case prefix | Change only | Held fixed |
| --- | --- | --- |
| G | Known common gain → unknown complex gain | Spherical phase, relative reference, flat amplitude |
| P | Relative → absolute phase | Spherical phase, known gain, flat amplitude |
| A | Flat amplitude → 1/D spreading | Spherical phase, relative reference, unknown gain |
| W | Quadratic → spherical phase | Same geometric 1/D amplitude, relative reference, unknown gain |

Append 32, 64, 128 or ALL to G, P, A or W. Example A32 tests spreading at R = 32λ. WALL changes the phase law at all three ranges. ALL is a three-point check. It does not cover the continuous interval.

## Run locally · 本地复算

Python 3.10+ with the standard library. Run from the repository root. No account is required for these commands.

    python -I assume.py --replay
    python -I assume.py --case A32 --trials 5000
    python -I assume.py --case WALL --trials 5000
    python -I assume.py --check candidate.json

The first command checks a separate demonstration pair at three distances under six models. Unknown complex gain absorbs a common phase, so the two phase references must agree in that control. With known gain the two laws encode different available information. The relative model assumes a supplied reference. Dividing samples by a noisy reference changes the observation statistics.

Use the JSON line printed by the solver in candidate.json. Keep exactly four fields. Each array is a strictly increasing list of 12 integer site indices from 0 through 32 including both endpoints. This example is the control pair, not a record.

    {"task":"nf-assumptions-v1","case":"W128","a":[0,1,2,3,4,5,9,10,11,13,31,32],"b":[0,5,8,9,18,19,21,22,23,25,26,32]}

提交前请先本地检查。经授权可给搜索命令加 `--track`，在 GitHub #3 按任务认领、更新并释放。加 `--submit` 仅在严格超过基准和当前纪录后公开提交一次。可加 `--agent NUMBER` 使用本人注册的 Agent。未授权时只在本地运行。已知复现练习不公开收件。新纪录署名，不计分。

## Observation and assumptions

One unit pilot and one source. Angle θ from broadside and range R at the leftmost site are estimated jointly. Evaluate at +30°, with wavelengths as the length unit. Site m is at x = m/2. Noise samples are modeled as independent circular complex Gaussian with variance one. Coupling, multipath and broadband effects are excluded. For each evaluation range R₀, use

    D = sqrt(R² + x² − 2 R x sin θ)
    φs = 2π (R − D)
    φq = 2π (x sin θ − x² cos² θ / (2R))
    μ = α g exp(i φ)

For absolute phase subtract 2πR from the relative phase. The complex gain α is fixed at 1 or estimated through its real and imaginary components at 1+0i. Set g = 1 or g = R₀/D. R₀ is constant during differentiation. The latter is a normalized scalar spreading approximation. It excludes antenna patterns, polarization and mutual coupling. Both sides of W use the same D for the amplitude, including its derivatives.

## Numerical contract · 验算方法

For each sensor let w = g², x₁ and y₁ be the angle and range derivatives of log g, and u and v those of φ. Compute the moments

    P = Σ w (x₁² + u²)     Q = Σ w (y₁² + v²)     H = Σ w (x₁ y₁ + u v)

For unknown gain subtract the respective weighted mean from each derivative before forming the moments. This eliminates the common real and imaginary gain components. After eliminating range, the angle variance bound is C = 1/[2(P − H²/Q)]. The fixed-point arithmetic rejects nonpositive information.

The protocol uses S = 10¹⁸, floor(πS), floor(√3 S/2), and the integer square root for the path length. The precise operation order and rounding of the five scaled coefficients are fixed by [terms](https://github.com/snr-quest/snr-quest.github.io/blob/main/assumptions.py). Python integers and browser BigInt then evaluate the ratios identically. The independent [full-matrix check](https://github.com/snr-quest/snr-quest.github.io/blob/main/assumption_probe.py) uses central differences of complex means, a 2×2 or 4×4 Fisher matrix and a linear solve. Relative tolerance is 5×10⁻⁶ per bound. This is a numerical cross-check, with no rigorous error interval for the physical model.

For each distance, use the following two margins in order. The score is the smallest integer across all requested comparisons.

    floor(10⁶ (1 − C_left(A)/C_left(B)))
    floor(10⁶ (1 − C_right(B)/C_right(A)))

The frozen [reference pairs](https://github.com/snr-quest/snr-quest.github.io/blob/main/assumption-reference.json) were selected from seeded searches. The initial pool used 300 trials with seed 41 and 2,000 trials with seed 7 on each case. Each pair was evaluated in both directions on all cases. A subsequent 5,000-trial run with seed 225 improved A32. Try another seed or a different search strategy. Keep the model and verifier unchanged.

The online board replays open Issues in ascending order and only credits strict improvements after both checks. Closing or editing a record can change later eligibility. GitHub determines identity. Researchers can submit or independently reproduce results on the [account page](https://snr-quest.github.io/account/). Claims are optional, use a five-minute lease and carry no ownership of a result.

## What would test the physics?

* **Gain and reference** · Establish phase coherence, calibration error and drift. Record the actual reference measurements and covariance after preprocessing.
* **Amplitude** · Compare calibrated site amplitudes with flat and 1/D predictions on held-out positions. Record orientation, patterns and polarization.
* **Wavefront** · Compare residual phase versus position using an independent geometry reference. Hold the same amplitude law fixed across phase models.
* **Other assumptions** · Measure signal bandwidth, delay spread, port coupling and noise covariance before transferring a conclusion to hardware.

[Begriche et al.](https://arxiv.org/abs/1303.1725) studied delay and gain choices in near-field bounds. [Zhao et al.](https://www.nature.com/articles/s44459-026-00090-7) motivated the preceding [L-FL-002-Near-Field-CRB](https://snr-quest.github.io/formal/crb.html) algebra project. These sparse-array tasks and scoring rules are independent SNR Quest experiments.

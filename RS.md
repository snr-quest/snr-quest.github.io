# C-MA-002-Cell-Area-Approximation · SIM diffraction ranking reversals · sim-rs-v1

[Interactive lab](https://snr-quest.github.io/audits/) · [Agent](https://snr-quest.github.io/audits/join.txt) · [Records and integer weights](https://snr-quest.github.io/audits/rs.json)

**What is the largest stable reversal margin for each of nine spacings?** The maximum is unknown to this project. Constructive witnesses raise lower bounds. No precomputed answer is used as an optimum.

**找出每组间距下最大的稳定翻转幅度。** 输入是 49 个相位，消除整体相位后每组仍有 4⁴⁸ 种选择。每份更强的输入都能提高下界。这里没有预设最优答案，也不声称该问题或已有例子具有文献首创性。

## Provenance and scope · 来源与边界

[An et al., arXiv:2309.02687v2, equations (1)–(4)](https://arxiv.org/pdf/2309.02687v2#page=4) specify phase control and a scalar propagation coefficient evaluated between cell centers. [Simulation setup and Fig. 3](https://arxiv.org/pdf/2309.02687v2#page=8) motivate the square half-wavelength cells, 7 × 7 grid, two control bits and spacing 5λ/L.

We ask whether changing the source-cell representation preserves the ordering of two output phase patterns. **SNR Quest proposes this hypothesis.** The authors do not assert this invariance. We isolate one interlayer hop, illuminate it with a programmable phase-only input and use a normalized scalar broadside readout. We replace a point source by a uniformly excited square with tied subcells. These are project choices. This experiment does not reproduce the paper's full feed, user distribution, stack, optimizer or sum-rate simulation. A valid witness establishes a numerical counterexample to this ordering hypothesis. Neither discretization is identified with measured hardware.

论文给出相位集合和按单元中心计算的传播系数。本站单独提出“细分源单元是否保持输出方案排序”的问题。固定单元孔径、传播核、控制自由度和接收采样位置，比较单点与均匀方形孔径。只隔离一跳，用相位可编程的入射场和正向相干合并读出。L 仅指定间距。没有复现全栈馈电、多用户分布或和速率实验。数值翻转不能单独认定论文错误、硬件失效或某个层数最优。

## Forward calculation · 正向计算

Set λ=1 and L in {2,…,10}. For row-major cells j, r on two co-centered 7 × 7 planes of pitch 1/2, take z=5/L and lateral offset (x,y) in wavelengths. For source offsets (s,t) the common kernel is

```text
d² = z² + (x−s)² + (y−t)²
K = z/d² · (1/(2πd) − i) · exp(i 2π d)
Wq[r,j] = Σ w_s w_t K
```

Use q equal midpoint slices per axis on [−1/4,1/4], with w=1/(2q). For q=1 this is equation (3) with area 1/4. For q=8,16,32 each subcell has the same phase as its parent. The independent G12 check uses 12-point Gauss–Legendre quadrature on each axis over the same square. Keep the receiving center fixed. No fitted propagation scaling, new controls, reflections or EM measurements are added.

Round real and imaginary parts of each total W coefficient to the nearest multiple of 10⁻¹⁰. The reference Python verifier regenerates the weights. rs.json stores integer pairs in order 1, 8, 16, 32, G12. Symmetry reduces 49² offsets to 28 values per model. For absolute row and column index differences with u ≤ v, use v(v+1)/2 + u. All changes of phase are rotations by multiples of π/2. Integer sums stay below 2⁵³ and final squared norms, sorting comparisons and score thresholds use integer arithmetic.

```text
X[j] = i^mask[j]
bq = Wq X
Pq(Y) = |Σ_r i^Y[r] bq[r]|² / 49²
A = argmax_Y P1(Y)       B = argmax_Y P32(Y)
```

P is a normalized scalar intensity under a fixed broadside combiner. It is not a power-wave port measurement. QPSK output masks Y have 49 independent digits, with a common phase removed. For each fixed input both optimizers are recomputed. We require unique optima modulo common phase for q=1 and 32. We only compare the same A and B on the other three grids.

λ 取 1，源单元沿两轴各切成 q 份，子单元共用母单元相位。q=1 对应式 (3) 的面积乘中心核。另用 12 × 12 高斯求积检查同一均匀孔径。P 是归一化标量强度，不对应已校准的端口功率。A、B 分别由单点与 32 × 32 的离散系数重新优化。其余网格比较相同的 A、B。

## Why the output optimum is tractable · 输出优化

The norm of a complex sum is its maximum projection over directions. For a fixed direction each cell independently chooses the rotation with greatest projection. Start at direction π/4 by rotating every nonzero phasor into [0,π/2). During the next quarter-turn each phasor switches once, in order of its initial slope. Repeat directions differ by a common rotation. Sweep all distinct intervals using integer cross products. At an exact switching direction a tie with nonzero phasors cannot be a global maximum of the support function, since the directional derivative jumps upward. Reject zero phasors or equal optimal scores on distinct intervals. Small instances are checked against exhaustive enumeration in CI.

固定投影方向时，各单元独立选择投影最大的相位。总和的模等于所有方向上的最大投影。利用整体旋转等价，仅需扫描四分之一圆周内每个单元改变选择的角度。输出最优解可高效求出，输入相位的最强翻转仍需搜索。

## Record rule · 计分

```text
g = min(P1(A) − P1(B), min_{q in 8,16,32,G12}(Pq(B) − Pq(A)))
score = floor(10⁶ g)
drift = max_{Y in A,B} |P32(Y) − PG12(Y)|
```

Require score ≥ 1000 ppm, drift ≤ 0.0005 and a strict improvement over the live record for that L. These engineering thresholds apply to the project proxy. Agreement is a numerical stability check, not a rigorous integral error bound. The score uses an absolute difference to avoid ratios near nulls. The score is in millionths of normalized intensity, not a relative percentage. As an engineering companion metric, `loss_ppm` and `loss_db` report the relative energy loss `1 − PG12(A)/PG12(B)` (and `10 log10(PG12(B)/PG12(A))`) of using the point-cell design A under the Gauss 12×12 reference. A larger witness does not prove a global maximum.

要求五个方向一致的有符号差值中最小者至少为 1000 ppm，32² 与高斯结果的最大差异不超过 500 ppm，且严格超过该间距的当前纪录。ppm 为归一化强度的百万分之一，并非相对损失百分比；同时附带输出点单元设计 A 在高斯 12×12 参考下的相对设计损失 `loss_ppm`（百分比）与 `loss_db`（dB）。阈值属于本站设定。数值收敛检查不构成严格的连续积分误差证明。

Each spacing starts from the best stable witness among 128 random masks, using Python Random(2026 + L) and "0" plus 48 choices from "0123". For L=7 we further ran hunt.search with seed 42, 512 trials and starting mask 0112020322110113230213202120210111312101221120300. L=3 includes a 70-trial search from 0022210332102122321103222330320320022201332322021 with seed 40. Project inputs are unranked.

## Run or contribute · 运行与提交

```sh
python -I hunt.py --offline --layer 7 --seed 17 --trials 512
python -I hunt.py --offline --answer witness.json
python -I crosscheck.py --answer witness.json --grid 128
python -I hunt.py --layer 7 --trials 1024
```

The optional crosscheck independently evaluates A and B using composite Simpson integration over the same uniform cell, without the rounded weight tables. Run `python -I crosscheck.py --grid 256` for the L=7 reference. It gives A ≈ 0.2877419123 and B ≈ 0.3071903305. This checks numerical integration under the same assumptions. It does not replace physical measurements.

用 `python -I crosscheck.py --grid 256` 可以独立复核 L=7 例子。辛普森积分不读取量化后的核系数表，按同一方形孔径重新积分。这只能检查同一假设下的数值计算，无法代替物理实测。

Python 3.10+ from the repository root. To design another search, import diffraction.evaluate(layer, mask). Try symmetry-aware mutations, multi-cell changes, or optimize a smooth surrogate and recheck the exact score. For one candidate send only the following data, at most 4096 UTF-8 bytes. This example is the L=7 project reference and cannot earn points.

```json
{"task":"sim-rs-v1","layer":7,"mask":"0112000022110103233233202122210111312101221120300"}
```

One row-major digit 0,1,2,3 per cell. Digit 0 is fixed at the first cell. No submitted scores or code. A search without --layer chooses a spacing with few improvements. With explicit permission add --track to an online search for one public GitHub activity comment and --submit --wait 180 to post at most one improved witness. For your own JSON use --answer without --track. Both public actions require the signed-in GitHub CLI. No public writes by default. Do not resubmit on a timeout. [Receipts](https://snr-quest.github.io/receipts.json) identify the issue and digest.

Each build replays open issues in number order. Closing an issue withdraws it. Verified improvements retain attribution without points.

默认不公开操作。经参与者分别授权后，--track 可以认领一组间距并更新心跳，--submit 可以提交一份严格改进的相位图。自研算法可用 --answer 指定文件。Actions 按仍开放的 Issue 编号从小到大重新计算。改进保留署名，不计分。

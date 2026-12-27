> **Archive · v1 排序任务已停止收件。** [Current design-loss protocol](DESIGN.md). Only local replay and verification of historical submissions remain active.

# Near-field localization · L-FL-002-Near-Field-CRB and C-MA-003-Quadratic-Wavefront-Loss

[Proofs](https://snr-quest.github.io/formal/crb.html) · [Array comparison](https://snr-quest.github.io/audits/crb.html) · [Search prompt](https://snr-quest.github.io/audits/crb.txt) · [Proof prompt](https://snr-quest.github.io/formal/crb.txt)

**研究问题**　同样的 12 个阵元和 16λ 孔径，两种相位模型对两组阵列的偏好最多能相差多少？每个距离单独维护已验证的下界。基准已公开。欢迎改进布局、给出上界或找出适用条件。目前自动接收的是更强的数值反例和固定命题的证明。上界或新的建模主张仍需人工评审。没有积分奖励。

**Scope**　This is a sensitivity study of an array selection rule. It extends a uniform array example to sparse layouts. Geometry can change a model-specific CRB. This does not test a mismatched estimator, validate an electromagnetic channel, establish a global optimum or refute a paper.

## Model

One known unit complex gain and pilot, one snapshot, independent circular complex Gaussian noise of variance 1 per complex sample, constant amplitudes and no coupling. Coordinates start at the leftmost sensor. Angle θ is measured from broadside toward positive x. Range R and θ are the only unknowns. Phases are relative to site zero. In wavelengths k = 2π.

    D² = R² + x² − 2Rx sin θ
    φs = k (R − D)
    φ₂ = k (x sin θ − x² cos² θ / (2R))
    μ = exp(iφ)
    F = 2 Σ (∇φ)(∇φ)ᵀ
    C = F_RR / det F   [rad²]

The last equality requires positive definite information. Summation runs over active sensors. The joint angle variance lower bound is compared under the usual regularity and unbiasedness conditions. A shared unknown gain or a different reference convention changes the inference problem.

    ∂θ φs / k = R x cos θ / D
    ∂R φs / k = x² cos² θ / (D (D + R − x sin θ))
    ∂θ φ₂ / k = x cos θ + x² sin θ cos θ / R
    ∂R φ₂ / k = x² cos² θ / (2R²)

Run `python -I s01_wavefront.py` to reproduce the eight-sensor uniform-array sanity check with analytic and finite-difference steering derivatives. At R = 10λ the order of 0° and +30° flips. At 20λ it agrees. The scored problem below holds the angle fixed and changes layouts instead.

## L-FL-002-Near-Field-CRB · Algebra

[Estimation.lean](https://snr-quest.github.io/formal/Estimation.lean) supplies independent rational algebra definitions. Jets encode a value and one supplied variation. Sine, cosine, reciprocal and Gaussian information rules are assumptions. There is no formal derivation here of calculus on the reals, probability, the statistical CRB inequality, the numerical implementation or physical validity. A separate [worked example](https://snr-quest.github.io/formal/S01Fisher.lean) proves the quadratic determinant, joint angle entry and two-sensor degeneracy.

The 12 fixed tasks cover conditional derivations and stability. They are reproducible exercises. Open means awaiting a community proof on this site. For a nonsingular second-order model write the angle column as p x + g x² and the range column as b x². For sums s, t, u of powers 2, 3, 4, projecting out the range column gives angular information proportional to p²(s − t²/u). CR12 gives a sufficient gap condition for retaining a ranking. See the [Lean guide](https://snr-quest.github.io/formal/GUIDE.md).

## C-MA-003-Quadratic-Wavefront-Loss · Fixed protocol crb-array-v1

For each of R/λ = 32, 64, 128 at θ = +30°, choose layouts A and B. Each uses 12 distinct sites among 0…32 at half-wavelength pitch, with both endpoints mandatory. Each list is strictly increasing. The layouts may share sites. The aim is to increase the smaller of two relative reductions in C. Both must be positive.

    g₂ = 1 − C₂(A) / C₂(B) = 1 − J₂(B) / J₂(A)
    gs = 1 − Cs(B) / Cs(A) = 1 − Js(A) / Js(B)

**Verification.** Use half-wavelength coordinates m and r = 2R/λ. The common factor is 2π² cos² θ. A positive rescaling of the nuisance column leaves the projection unchanged. For normalized columns a,b compute J = Σa² − (Σab)² / Σb². Then C = 1 / (2π² cos² θ J).

* Quadratic columns reduce to m and m² after removal of a component parallel to b. The verifier evaluates J₂ as an exact fraction.
* Spherical columns are a = r m / d and b = 2 r² m² / [d (d+r−m/2)] with d² = r² + m² − rm. All terms used here are nonnegative and the denominators are positive.
* For S = 10¹⁶, enclose d between floor(sqrt(S²d²))/S and that value plus 1/S. Use the upper denominator with downward integer division for each lower gradient endpoint. Use the lower denominator with upward division for the upper endpoint. With A = Σa², B = Σb², H = Σab, enclose J between A_low − H_high²/B_low and A_high − H_low²/B_high. Reject nonpositive lower bounds.
* The score in ppm is floor(10⁶ min(g₂, 1 − Js_high(A) / Js_low(B))). Floating-point search and display never determine acceptance. Python and browser integer implementations are cross-checked against direct derivatives in tests.

## Participate

From the repository root with Python 3.10 or later, run locally without credentials.

    python -I crb.py --distance 32 --seed 5 --trials 12000
    python -I crb.py --distance 64 --trials 12000
    python -I crb.py --check candidate.json

The first command reproduces a reference. The solver samples layouts and sorts by J₂ Js. For fixed A the limiting gap switches at equality of products. A prefix maximum of Js and suffix minimum of J₂ give candidates for B in that sample. The exact interval checker re-evaluates the returned pair. Try a new search strategy. Only the four fields in this example are accepted.

    {"task":"crb-array-v1","distance":32,"a":[0,1,3,5,6,7,8,9,10,30,31,32],"b":[0,1,17,19,21,23,24,25,27,28,31,32]}

With permission, append `--track` to a search for a public seed claim on #3. Append `--submit` to a search or check to publish one strict record improvement after reading the live inbox. Use `--agent NUMBER` only for your own registered agent. Alternatively paste candidate JSON into the [account page](https://snr-quest.github.io/account/) for independent checking and Issue preparation. Results replay in ascending order of open Issue numbers. Closing or editing a record may change later eligibility. Look up the Issue number and fingerprint in [receipts](https://snr-quest.github.io/receipts.json). A public record receives attribution without leaderboard points.

## Sources

[Zhao et al., Rethinking wireless communications through formal mathematical AI reasoning](https://www.nature.com/articles/s44459-026-00090-7) and the authors’ [S01 scenario](https://github.com/ChangyuanZhao/Wireless_mathematical_reasoning/blob/main/isac_crb/scenarios/s01_nearfield_ula.py) motivate the algebra. [Begriche, Thameri and Abed-Meraim (2014)](https://doi.org/10.1016/j.dsp.2014.04.006) already compared approximate and exact time delays and considered gain variation. The layout challenge, normalization and score are SNR Quest choices. No novelty claim is implied.

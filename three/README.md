# C-CD-003-Three-Output-Sector · Three outputs, four directions

[Interactive case](https://snr-quest.github.io/discovery/three.html) · [Detailed mathematical draft in Chinese](K3.zh.md) · [Predecessor C-CD-002-Two-Output-Sector](https://snr-quest.github.io/discovery/sector.html)

**Open conjecture.** For every $N\ge5$ and $0<w<3/2$, do some four spatial frequencies determine the exact optimum over the entire sector? Requiring them to be $-w,-b,b,w$ is a stronger conjecture. The arguments below are research drafts awaiting independent review. No formal proof or priority claim.

## Model and quantifiers

There are N identical elements in a calibrated uniform linear array, a narrowband far-field path and white noise. The front end has three fixed orthonormal, unconstrained complex weights. The backend combines the outputs optimally for the actual direction. Spatial frequency offset t is measured in DFT bins, with half-width w. This is a mathematical model, not a field measurement or a phase-only hardware result.

$$a_n(t)=N^{-1/2}\exp(2\pi i(n-(N-1)/2)t/N),\quad 0\le n<N.$$

For a set E of frequencies let

$$V_K(E)=\max_{P=P^*=P^2,\ \mathrm{tr}P=K}\ \min_{t\in E} a(t)^*P a(t).$$

This is the best worst-case SNR fraction relative to full matched combining. The question is whether there exists a set T of four points in the interval I with $V_3(T)=V_3(I)$. It does not say that any receiver fitted to the four points will work, or that any four test directions suffice.

## Analytical arguments to review

1. **Reduction to an optimal design.** On this Fourier curve, a positive contraction X with trace K can be replaced by a projection with the same complete response. Let L sum matrix diagonals. Minimize the squared distance of L(Y) to L(X) over the contractions of trace K, plus $\epsilon\mathrm{tr}(DY)$, where D has diagonal 0 through N−1. At the minimum the gradient is Hermitian Toeplitz plus $\epsilon D$. Its leading and trailing principal blocks differ by $\epsilon I$, so interlacing gives a simple spectrum. The unique linear minimizer for that gradient is a rank-K projection. Take a convergent subsequence as $\epsilon$ tends to zero. Minimax and Ky Fan then give an equivalent problem of minimizing the sum of the K largest eigenvalues of the steering covariance over probability measures on I. The target is a least favorable measure with at most K+1 atoms. For N=K+1 use [Yang & Xie, Theorem 2](https://arxiv.org/pdf/1605.02431#page=6).
2. **Narrow sectors.** For fixed K the first K Taylor vectors give a residual norm of order $w^K$. At K fixed scaled nodes a Vandermonde inversion forces the first K projected residual derivatives at zero to vanish asymptotically. The next derivative remains bounded away from zero since the derivative Gram matrices converge to a positive definite moment matrix. Thus the derivative of order 2K of the squared residual is positive throughout a sufficiently narrow sector. By Rolle's theorem at most K+1 maxima exist counting each interior contact twice in the zero bound. They must support the optimal measure. This argument does not give a practical cutoff.
3. **Failure for wide sectors.** A distribution on K+1 points has rank at most K+1, so its top K eigenvalues sum to at least K/(K+1). When $w>K/2$, continuously translated sets of K+1 orthogonal DFT vectors fit inside I. If the receiver guaranteed K/(K+1), all translated contacts would tie, making a trigonometric polynomial constant on an interval. Its full-period mean is K/N, impossible for N>K+1. In particular for N=5, K=3, w=2 the exact optimum is 3/5 while every four-point optimum is at least 3/4.
4. **At w=1.5.** Take the four orthogonal columns of V at $-1.5,-0.5,0.5,1.5$. Set $\delta=\pi/N$, $g=1/(2\cos\delta)$, $p=(1-g+\sqrt{(1-g)^2+8})/4$, $\phi=\arccos p$. For $z=(1,-e^{i\phi},e^{-i\phi},-1)^T/2$ use $P=V(I-zz^*)V^*$. The proposed argument in §5 cancels the inner cotangent coefficients and bounds leakage into all other DFT directions using [partial fractions](https://dlmf.nist.gov/4.22). It yields a uniform 3/4 guarantee. In contrast, adjacent sums correspond to zero phase and dip between the four contacts. This distinction matters even if four directions turn out to determine the optimum.

![Two receivers at the same four contacts](critical.png)

## Reproduce the 56 continuous-sector bounds

Run these commands from the extracted kit or the three directory.

    python -I verify.py
    python crosscheck.py

The first uses Python 3.10+ and its standard library. It verifies the full grid and bounds.csv against certificates.json. For each rational tangent coordinate, the lower bound comes from a specific three-row integer basis and polynomial nonnegativity over the entire interval via Bernstein subdivision. The upper bound uses four directions and two exact positive semidefinite tests on the centered weighted Gram matrix. The nominal angular half-width is enclosed by a rational arctangent series. Rescaling the interval and four nodes changes their bounds by at most 7 times the width error. The resulting gap is at most 0.00000000224 in energy fraction. This is a tolerance, not an equality proof.

The second requires NumPy. It checks the certificates numerically with QR and SVD, tests the cotangent identity on eleven sizes and rejects four corrupted examples. Run search.py with SciPy and NumPy to generate a separate regenerated.json, then python -I verify.py regenerated.json to check the new witnesses. The search can fail without refuting the conjecture. The default check also verifies the shipped CSV. Figure regeneration uses Matplotlib and a Chinese font.

**What would settle it?** A positive result requires existence for every allowed pair N,w. To refute it one must exclude every possible four-point set for at least one pair. A single bad choice of phase or a failure of the symmetric search does not do this.

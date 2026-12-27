# C-CD-002-Two-Output-Sector · Three points for a two-channel receiver

**Candidate proof for independent review, 2026-12-26.** No priority claim. Two conditional algebraic steps are checked in Lean. The full analytical argument below still needs independent scrutiny.

## 1 · Precise claim

A calibrated uniform linear array has $N\ge3$ identical elements in white noise, one narrowband far-field path, and two fixed complex linear receiver outputs with orthonormal weights. The backend can combine the outputs coherently for each actual direction. No constant-modulus constraint. After removing the nominal phase slope, express spatial frequency in DFT bins. With a **centered phase reference**, define

$$a_n(t)=N^{-1/2}e^{2\pi i(n-(N-1)/2)t/N},\qquad 0\le n<N.$$

For $0<w\le1$ write $a_-=a(-w), a_0=a(0), a_+=a(w)$. Define $S=\operatorname{span}\{a_-+a_0,a_0+a_+\}$ and $f(t)=\|P_S a(t)\|^2$. Orthonormalize the generators before measuring energy. Ordinary steering vectors referenced to element zero must be rephased **before addition**.

Set $K(t)=\sin(\pi t)/(N\sin(\pi t/N))$ with $K(0)=1$, $q=K(w)$, $d=K(2w)$, $Z=3+4q+d$ and $D=1+d-2q^2$. The claim is

$$\max_{\dim U=2}\min_{|t|\le w}\|P_Ua(t)\|^2
=f(0)=f(\pm w)=2(1+q)^2/Z.$$

Energy equals the SNR fraction relative to full matched combining under the stated assumptions. This is a separate ideal array problem inspired by C-CD-001-Robust-Focusing. It does not assume that an occluded near field follows a single steering vector.

## 2 · The three-point upper bound

$V=[a_-,a_0,a_+]$ has full column rank by the Vandermonde determinant. Its Gram matrix has first row $(1,q,d)$ and second row $(q,1,q)$, so $D>0$. Put $p=(1+q,1+d+2q,1+q)/Z$. These are positive weights summing to one. For $R=V\operatorname{diag}(p)V^*$ the minimum is bounded by the three-point mean $\mathrm{tr}(P_U R)$ and hence by the largest two eigenvalues summed (Ky Fan). Compute the nonzero spectrum via the weighted Gram matrix. Its odd eigenvalue times $Z$ is $(1+q)(1-d)$. The symmetric block times $Z$ has diagonal entries $(1+q)(1+d),1+d+2q$ and off-diagonal $\sqrt{2(1+q)(1+d+2q)}q$. Its eigenvalues are $D$ and $(1+q)(1+d+2q)$.

Here $0\le q\le1$ and $d\le q^2$. Indeed $d\le0$ for $w\ge1/2$. Otherwise write $\theta=\pi w/N$ and use $\tan(N\theta)\ge N\tan\theta$ (convexity) and $d=q\cos(N\theta)/\cos\theta$. The odd eigenvalue times $Z$ minus $D$ is $q+2q^2-(2+q)d\ge q-q^3\ge0$. The other difference is $qZ\ge0$. Thus the upper bound is $1-D/Z$.

In the candidate, projecting the two generators onto $S^\perp$ gives zero, so the three residual vectors have equal lengths. The even generator $a_-+2a_0+a_+$ is orthogonal to the odd $a_+-a_-$. The latter is orthogonal to $a_0$. Thus $f(0)=4(1+q)^2/(2Z)=1-D/Z$. This leaves the interior.

## 3 · From the array to one sign change

Let $\theta=\pi w/N$, $a=N\theta$, $m_n=2n+1-N$, $E_n=1+\cos(m_n\theta)$ and $O_n=\sin(m_n\theta)$. These real orthogonal vectors span S over the complex numbers. Write $A=E^TE$, $B=O^TO$, and $\beta=(A-B)/(A+B)$. Both norms squared are positive. Since $A-B=N(1+2q+d)>0$, we have $0<\beta<1$.

At lag $1\le l<N$ put $M=N-l$, $x=l\theta$, $C=\cos x$, $y=a-x=M\theta$. Sum only over valid indices. Define

$$L_l=B\sum_n E_nE_{n+l}+A\sum_n O_nO_{n+l}.$$

The cosine expansion is

$$f(t)-f(0)=-\frac{4}{NAB}\sum_{l=1}^{N-1}L_l\sin^2(\pi lt/N).$$

For $z=(2n+1-M)\theta$ the paired phases are $z-x,z+x$. With $v=\cos z$, the two products are $(v+C)^2$ and $C^2-v^2$. Thus each contribution divided by $A+B$ is $(v+C)(C-\beta v)$. Since $|z|+x\le (N-1)\theta<\pi$, $v+C>0$. Consequently all lags with $C\le0$ are strictly negative.

For $C>0$ the averages of $v$ and $v^2$ are, by geometric summation,

$$p=\frac{\theta}{\sin\theta}\frac{\sin y}{y},\qquad \frac12+\frac{p\cos y}{2\cos\theta}.$$

Therefore $L_l/[M(A+B)C]=F(x)$, where we now extend the expression to continuous $0<x<\min(a,\pi/2)$:

$$ F=C-\beta/(2C)+pG,\quad G=1-\beta-\frac{\beta}{2\cos\theta}(\cos a+\sin a\tan x). $$

## 4 · Every zero is descending

Write $s=\sin x$ and $h=p'/p=1/y-\cot y$. We have $G'\le0$ since $a\le\pi$. The function $1/y-\cot y$ is positive and increasing for $0<y<\pi$ by its zero limit at zero and derivative $\csc^2y-1/y^2>0$. Since $y\le\pi-x$,

$$0<h\le1/(\pi-x)+\cot x<1+\cot x.$$

At any zero $pG=\beta/(2C)-C$. Differentiating F, substituting that identity only at the zero and multiplying by $2sC^2>0$ gives

$$2sC^2 F'\le hsC(\beta-2C^2)-s^2(2C^2+\beta)<0.$$

If $\beta\le2C^2$ the strict sign is immediate. Otherwise use $hs\le C+s$. The negative of the resulting upper bound equals

$$2C^2(1-\beta)+\beta-sC(\beta-2C^2)>0,$$

since $sC\le1/2$. This last algebraic implication is Sector.descending in Lean. A differentiable function with strictly negative derivative at each zero cannot go from a negative value to a nonnegative value. Otherwise the first zero on that closed segment would have nonnegative left derivative. Hence the lag signs have at most one change from positive to negative, allowing zeros. The continuous extension is used only where C is positive.

## 5 · From one sign change to the sector guarantee

Set $b_l=L_l\sin^2(l\theta)$. By equality at the endpoints $\sum b_l=0$. The factors multiplying the lags are positive because $0<l\theta<\pi$. If all terms vanish we are done. Otherwise both signs occur and one can split after the last positive term.

For $0<|t|<w$, put $u=|t|/w$ and $r_l=(\sin(ul\theta)/\sin(l\theta))^2$. These weights increase with l. Indeed the logarithmic derivative of $\sin(uz)/\sin z$ is $u\cot(uz)-\cot z>0$, since $z\cot z$ decreases on $(0,\pi)$ by $\sin z\cos z<z$. For the split index k, $b_l r_l\le b_l r_k$ on both sides. Summing gives $\sum b_l r_l\le0$ (Sector.reweight). By the cosine expansion $f(t)\ge f(0)$, as claimed. The endpoints and center were handled separately.

## 6 · Scope, checks and prior art

For $N=4,w=1.5,t=1$ the candidate retains about 0.29578 while selecting two individual sensors keeps 0.5 everywhere. This rules out unrestricted extrapolation. It does not establish the largest width of validity. For $N=32,w=0.75$ the predicted worst fraction is 0.847921. The top two eigenvectors of the sector-average covariance with entries $\mathrm{sinc}(2w(i-j)/N)/N$ (normalized sinc) retain 0.761714 at the edge. This edge value only upper bounds their minimum.

The literature search used public English and Chinese web results and arXiv full-text search. Keywords included worst-case beamspace preprocessing, sector gain, orthogonal beams, sampled sinusoid approximation, Kolmogorov two-width of Fourier curves, max-min PCA, quantum projection and variation diminution. To match, a result needs the same continuous frequency arc, complex rank-two constraint, finite N range and exact minimax value or an equivalent implication. No such proof was located. This is not an exhaustive novelty certification.

- [Hassanien & Vorobyov, §III-B](https://arxiv.org/pdf/1007.0436#page=8) study energy concentration through sector integrals. [Li & Lu](https://www.ee.bilkent.edu.tr/~signal/defevent/papers/cr1075.pdf) address interference nulls in reduced beamspace. Neither criterion alone certifies the continuous minimum here.
- [Zhu & Wakin](https://arxiv.org/pdf/1507.00029#page=14) give uniform sinusoid approximation results with DPSS dictionaries. Uniform accuracy bounds do not identify the exact best two-dimensional space in this regime.
- Equivalently, the squared Kolmogorov two-width of this normalized complex arc would be $D/Z$. [Micchelli & Pinkus](https://msp.org/pjm/1977/71-2/pjm-v71-n2-p16-s.pdf) treat exact widths in a different norm. The argument here uses a single sign change, without assuming total positivity of the sinc kernel.
- [Tantipongpipat et al.](https://arxiv.org/pdf/1902.11281#page=24) study multi-criteria dimensionality reduction. The covariance of each direction here has rank one and the criteria range over a continuum.
- [Rastegin, §II](https://arxiv.org/pdf/0903.4543#page=2) states the Ky Fan maximum principle in quantum information. It explains the weighted three-state upper bound. The sign argument is separate.

Run python sector_numeric.py with NumPy for independent QR and lag checks. Run python sector_conjecture.py 3 8 32 for integer certificates at given N. The finite test uses a sine basis divided by sin θ, which leaves the projector unchanged. It verifies bivariate Bernstein positivity, not the derivative argument. Under Linux with Lean 4.36.0, Git, Lake and Python, run bash replay_sector.sh to fetch pinned Mathlib and check the two conditional lemmas.

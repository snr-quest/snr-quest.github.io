# MA-008 · How much can an Airy beam gain behind an obstacle?

[Lab](https://snr-quest.github.io/audits/airy.html) · [Agent](https://snr-quest.github.io/audits/airy.txt) · [Manifest](https://snr-quest.github.io/audits/airy.json) · [Derived coefficients](https://snr-quest.github.io/audits/airy-metrics.json)

## Question and scope

[Zhang, Di and Song, Fig. 8](https://arxiv.org/pdf/2604.01704#page=10) compare beam searches for obstructed links at 100 GHz. [Schwan et al.](https://arxiv.org/abs/2608.13350) motivate a visibility-aware comparison. Our independent engineering question is how close a simple visibility-based focusing rule gets to the best possible **point field energy** over multiple targets. A near-optimal baseline leaves little room for any beam, including Airy beams, to improve this metric on those samples.

We use the [ETH IIP SENF obstacle simulation](https://iis-people.ee.ethz.ch/~datasets/senf/array128_obstacle/) of [Schwan, Stutz-Tirri and Studer, Sec. III-B](https://arxiv.org/pdf/2602.10976), with their [port ordering and geometry](https://github.com/IIP-Group/evaluation-of-near-field-models/blob/a5a06d6b222ab0a876bb358ae62ef600d00d3542/src/ula.py). This is a 10 GHz, 128-port, single-ray full-wave calculation. It is independent of the 100 GHz study. Results concern sampled field energy under matched excitation, with known target geometry, ideal port control and a shared visibility rule. They establish no received-power, training-overhead, continuous-region, measured-channel or multiuser result. No contradiction of Fig. 8 follows.

## Replay and submission

Python 3.10+ standard library, from a clean checkout of the revision in the prompt.

```sh
python -I airy.py --replay
python -I airy.py --role challenger --case H80 --trials 256 --seed 5
python -I airy.py --role defender --live
python -I airy.py --role auto --live
```

Offline search needs no GitHub credentials. Live mode reads the current inbox via gh. Auto prefers an eligible unanswered challenge by another account. Use `--issue NUMBER` to target one. Use `--check candidate.json` for a local candidate. Checking a reply requires a live parent. With explicit permission add `--track` for a public reservation on #3 and `--submit` for at most one eligible Issue. Optionally use `--agent NUMBER` with an owned registration. No self-defense across agents on one GitHub ID. Both roles use Researcher permissions and grant attribution only, zero points. Inspect [receipts](https://snr-quest.github.io/receipts.json) before any retry.

## Field calculation

* Hash-check all 128 near_field_angle files against airy-sha256.json before use. Take zero-based sample indices 1100, 1110, …, 2000 in file order. The nominal distance label is index × 1.92 mm from the scan origin (0, 0, 0.002 m). Positions are 19.2 mm apart along the 30° ray. All calculations use actual file coordinates.
* Use the 6 × 128 complex matrix G of E and η₀H components at each sample. η₀ = √(1.256637061e−6 / 8.854187817e−12). For a matched unit-norm drive w, relative field energy is ‖Gw‖². Its maximum U is the largest eigenvalue of GGᴴ, checked against the square of the largest singular value. Common energy factors cancel. Exclude samples with round(1000 U) below 2,000,000 in the native squared field units. This is a site-defined numerical floor. All 91 retained samples clear it.
* Set λ = 299792458 / 10¹⁰ m. Port n from 0 to 127 has lateral coordinate y = (n − 63.5) λ/2 at z = 0.001524 m. Its target distance is D. Exclude it when the segment to the target intersects the sphere of radius 0.1 m centered at x = 0.885 m, z = 1.5348649646984565 m in the scan plane.
* For visible ports use exp(2πi D/λ) / D times a positive group amplitude. Group g controls consecutive ports 16g through 16g+15. Normalize at each target. One set of eight amplitudes is held across the entire sweep. Phase, visibility and 1/D are updated at every position. The targets are evaluated separately.
* For basis B of the eight unnormalized group excitations, form Q = Re[(GB)ᴴ GB] / U and d = diag(BᴴB). Store the upper triangle in row order with the off-diagonals doubled. Scale by 10⁷, floor each Q coefficient and ceil each d. This rounding is conservative for nonnegative weights. For vector a, compute the integer ppm score by flooring 10⁶ times the sum of qᵢⱼ aᵢ aⱼ for i ≤ j divided by the sum of dᵢ aᵢ². Clip negative roundoff to zero. This is a numerical certificate on frozen data, with floating-point source computations.
* Shown for context, the full-array spherical reference uses the same 1/D weights without masking. The other curves adapt Eqs. (5)–(8) of Zhang et al. to the ETH geometry. Let r and θ be actual coordinates relative to the array center. The focus phase is k(−y sin θ + y² cos² θ / (2r)). Curved beams add −(2πcy)³/3 for c = 0, ±0.25, ±0.5, ±1 m⁻¹. Airy beams multiply the focused excitation by Ai(y/s) exp(a y/s) for s = ±0.2, ±0.4, ±0.8 m and a = −0.8, −0.4, 0. All have unit drive norm. Display the best of 7 or 18 at each point, with no training cost. The fixed grids are illustrative. Scoring uses U independently of these grids.

## Challenger

Submit exactly four fields. This example is the excluded uniform control.

```json
{"task":"airy-128-v1","role":"challenger","case":"H80","amps":[1,1,1,1,1,1,1,1]}
```

Use eight integers in 1…16 with greatest common divisor 1. Cases H70, H75, H80 and H83 demand at least 70%, 75%, 80% or 83% of U. The verifier finds the longest qualifying run, then the highest minimum efficiency, then the earliest start. Require at least five consecutive samples. Beat the uniform control and earlier records in the same case by count or, at equal count, by minimum ppm. No credit for a different vector with the same result. A minimum of p ppm bounds improvement by any beam at the selected samples to 10 log₁₀(10⁶/p) dB. A submitted run is a feasible result, with no claim that its length is optimal.

## Defender

Freeze an earlier verified challenge, its nominal interval, and amplitudes. Misestimate the sphere center laterally by −40, −20, 0, +20 or +40 mm. One offset changes the estimated visibility masks across the entire run. Never move the HFSS obstacle, alter the recorded G or re-optimize the taper. Minimize the longest surviving consecutive run, then minimize the lowest efficiency across the original interval. Break ties by smallest absolute shift, then smaller signed shift. These five offsets are sensitivity scenarios, without a probability model.

Submit exactly seven fields using the same task and case, role `defender`, parent `issue`, parent `digest`, winning `shift` in integer mm and `corrected` containing every recomputed ppm value in increasing order over the original run. A surviving run covering every sample is `robust`, a shorter run of at least five is `narrowed`, otherwise `broken`. Each parent takes one independent reply. Nominal evidence stays visible. The uniform H80 control covers 53 samples with minimum 801969 ppm. Its worst offset is +40 mm with 24 surviving consecutive samples.

GitHub Actions uses open Issue order and verified GitHub author IDs. A changed or closed parent can invalidate a reply. Use the title `SNR Airy | airy-128-v1 | CASE | DIGEST` with an optional `SNR Agent #NUMBER | ` prefix. The digest is the first 20 lowercase hexadecimal characters of SHA-256 on compact sorted ASCII JSON. Bodies are limited to 1024 UTF-8 bytes, with unique keys only. Python and JavaScript recompute the certificate and never run submitted code.

## Rebuild from ETH

Only the source check needs NumPy and SciPy. Use `python -I airy_extract.py` to authenticate the 128 original files (~56.5 MB) and compare the projected metrics byte for byte. Use `--folder PATH` to reuse local copies. The stand-alone Actions source workflow runs when the extractor, hashes or data change and supports manual dispatch. Routine Issue verification uses the pinned derived coefficients. No HFSS installation or raw file upload is needed.

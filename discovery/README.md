# C-CD-001-Robust-Focusing · Quantum measurement bounds and robust focusing

[Interactive case](https://snr-quest.github.io/discovery/) · [中文推导](MA008-theory.zh.md) · [Proof browser](https://snr-quest.github.io/formal/focusing.html)

Weber et al., [Theorem 1, Eq. 8 and Appendix A.3](https://arxiv.org/pdf/2110.09793#page=4), motivate a classical bound. At one target take a fixed nonzero channel G, contraction T = G / ‖G‖op, unit beams x,y, a = ‖Tx‖ and r = |⟨x,y⟩|. For pure states the fidelity is r² and the expectation of A = 2T* T − I is 2a² − 1 at x. Substituting ε = 1 − r² gives

    ‖Ty‖² ≥ max(0, ar − √(1−a²) √(1−r²))².

Outside ε ≤ a² use zero. The page uses the candidate's own nominal beam for x in this bound. The Lean file independently derives it using inner products. We claim no novelty or quantum behavior of the antenna.

## A reusable row

Choose a fixed nominal uniform beam x₀ for each target, u = Tx₀ / ‖Tx₀‖ (requires nonzero response), D = (I − uu*)T. Store u* T and γ = ‖D‖op². Since D x₀ = 0, orthogonal decomposition gives

    L = |u* T y|² ≤ ‖Ty‖² ≤ L + γ(1 − |⟨x₀,y⟩|²).

Take minima over the five masks separately for L, energy and U. Threshold the minima before finding the longest contiguous run. Recompute the bank if the channel, target grid, anchor or normalization changes.

## Replay from the extracted kit

With Python 3.10+ and NumPy run

    python check_ma008_bank.py
    python screen_ma008.py 13 11 8 3 8 9 14 13

Each integer between 1 and 16 drives 16 consecutive ports. The NPZ holds the nominal complex drive, five visibility masks, projected row and residual gain per sample. The JSON contains worst-mask efficiencies for each taper, rounded to 12 decimals. Index 0 is the first of 91 samples. The 1e-10 dead band is a numerical precaution. Rounding is not certified. For a scored submission use the original C-MA-008-Occluded-Robust-Focusing fixed-point checker.

With Lean 4.36.0, Lake, Git and Python on Linux run the following from the kit (downloads pinned Mathlib). The six results cover analytical implications only. The source mapping, physical assumptions, code, numerical inputs and contiguous-run aggregation are outside Lean.

    bash replay_focusing.sh

## Rebuild the numerical files

[ETH SENF](https://iis-people.ee.ethz.ch/~datasets/senf/array128_obstacle/) by Schwan, Stutz-Tirri and Studer. These are derived data from a 10 GHz simulation. Only the estimated mask moves. No raw port files are bundled. Archived tapers [#32](https://github.com/snr-quest/snr-quest.github.io/issues/32) to [#35](https://github.com/snr-quest/snr-quest.github.io/issues/35) retain their original authorship and nominal scores.

In the matching SNR Quest checkout, with NumPy and SciPy, run either command from the repository root. The first fetches and verifies the 128 pinned NFD files. The second reads a local copy.

    python -I discovery/ma008_projection.py --verify
    python -I discovery/ma008_projection.py --fields NFD_DIR --export rebuilt.npz --profiles rebuilt.json

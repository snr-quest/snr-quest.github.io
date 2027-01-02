import HolePlateLimits
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

def rmin (A c : ℝ) : ℝ := min (min (c - A) (-1 - c)) 2

lemma rmin_pos {A c : ℝ} (hAc : A < c) (hc1 : c < -1) : 0 < rmin A c := by
  dsimp [rmin]
  apply lt_min
  · apply lt_min <;> linarith
  · norm_num

lemma rmin_le_left {A c : ℝ} : rmin A c ≤ c - A := by
  dsimp [rmin]; exact le_trans (min_le_left _ _) (min_le_left _ _)

lemma rmin_le_right {A c : ℝ} : rmin A c ≤ -1 - c := by
  dsimp [rmin]; exact le_trans (min_le_left _ _) (min_le_right _ _)

lemma rmin_le_two {A c : ℝ} : rmin A c ≤ 2 := by
  dsimp [rmin]; exact min_le_right _ _

lemma root_sep {A c r s : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hr : r = A ∨ r = c ∨ r = -1 ∨ r = 1)
    (hs : s = A ∨ s = c ∨ s = -1 ∨ s = 1) (hrs : r ≠ s) :
    rmin A c ≤ |r - s| := by
  have hAc' : A < -1 := lt_trans hAc hc1
  have hL : rmin A c ≤ c - A := rmin_le_left
  have hR : rmin A c ≤ -1 - c := rmin_le_right
  have hTwo : rmin A c ≤ 2 := rmin_le_two
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)]
    rcases hr with h | h | h | h <;> subst r <;>
      rcases hs with h2 | h2 | h2 | h2 <;> subst s
    all_goals try contradiction
    all_goals linarith
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    rcases hr with h | h | h | h <;> subst r <;>
      rcases hs with h2 | h2 | h2 | h2 <;> subst s
    all_goals try contradiction
    all_goals linarith

lemma norm_sub_root_ge_of_near {w : ℂ} {r s ε D : ℝ}
    (hre : |w.re - r| ≤ ε) (_hs : s ≠ r)
    (hsep : D ≤ |r - s|) (hε : ε ≤ D / 2) :
    D / 2 ≤ ‖w - (s : ℂ)‖ := by
  have hre_norm : |w.re - s| ≤ ‖w - (s : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (s : ℂ))
    have hre_eq : (w - (s : ℂ)).re = w.re - s := by simp
    rwa [hre_eq] at h
  have htri : |r - s| ≤ |r - w.re| + |w.re - s| := by
    have := abs_sub_le (r) (w.re) (s)
    -- |r - s| ≤ |r - w.re| + |w.re - s|
    exact this
  have hrw : |r - w.re| ≤ ε := by
    rw [abs_sub_comm]; exact hre
  have hlower : D - ε ≤ |w.re - s| := by linarith
  linarith

end CD005Cauchy

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma sqrt_factor_ge_near_root {A c r s ε : ℝ} {w : ℂ}
    (hAc : A < c) (hc1 : c < -1)
    (hroot_r : r = A ∨ r = c ∨ r = -1 ∨ r = 1)
    (hroot_s : s = A ∨ s = c ∨ s = -1 ∨ s = 1)
    (hne : s ≠ r) (_hεpos : 0 < ε) (hεhalf : ε ≤ rmin A c / 2)
    (hre : |w.re - r| ≤ ε) :
    Real.sqrt (rmin A c / 2) ≤ ‖Complex.sqrt (w - (s : ℂ))‖ := by
  have hsep := root_sep hAc hc1 hroot_r hroot_s (Ne.symm hne)
  have hdist : rmin A c / 2 ≤ ‖w - (s : ℂ)‖ :=
    norm_sub_root_ge_of_near hre hne hsep hεhalf
  rw [norm_sqrt]
  exact Real.sqrt_le_sqrt hdist

lemma sqrt_root_factor_ge {r ε : ℝ} {w : ℂ}
    (hroot_dist : ε ≤ ‖w - (r : ℂ)‖) :
    Real.sqrt ε ≤ ‖Complex.sqrt (w - (r : ℂ))‖ := by
  rw [norm_sqrt]
  exact Real.sqrt_le_sqrt hroot_dist

lemma norm_Y_near_root_lower {A c r ε : ℝ} {w : ℂ}
    (hAc : A < c) (hc1 : c < -1)
    (hr : r = A ∨ r = c ∨ r = -1 ∨ r = 1)
    (hεpos : 0 < ε) (hεhalf : ε ≤ rmin A c / 2)
    (hre : |w.re - r| ≤ ε) (hroot_dist : ε ≤ ‖w - (r : ℂ)‖) :
    Real.sqrt ε * (Real.sqrt (rmin A c / 2)) ^ 3 ≤ ‖Y A c w‖ := by
  let D : ℝ := Real.sqrt (rmin A c / 2)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hroot : Real.sqrt ε ≤ ‖Complex.sqrt (w - (r : ℂ))‖ :=
    sqrt_root_factor_ge hroot_dist
  have hYnorm_common : ‖Y A c w‖ =
      ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    dsimp [Y]
    rw [norm_mul, norm_mul, norm_mul]
  rcases hr with h | h | h | h
  · subst r
    have hs1 : D ≤ ‖Complex.sqrt (w - (c : ℂ))‖ := by
      apply sqrt_factor_ge_near_root hAc hc1 (Or.inl rfl) (Or.inr (Or.inl rfl)) ?_ hεpos hεhalf hre
      exact ne_of_gt hAc
    have hs2 : D ≤ ‖Complex.sqrt (w - (1 : ℂ))‖ := by
      apply sqrt_factor_ge_near_root hAc hc1 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) ?_ hεpos hεhalf hre
      exact ne_of_gt (show A < 1 by linarith [lt_trans hAc hc1])
    have hs3 : D ≤ ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
      apply sqrt_factor_ge_near_root hAc hc1 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) ?_ hεpos hεhalf hre
      exact ne_of_gt (show A < -1 by linarith [lt_trans hAc hc1])
    rw [hYnorm_common]
    have heq : Real.sqrt ε * D ^ 3 = Real.sqrt ε * D * D * D := by ring
    rw [heq]
    gcongr
  · subst r
    have hroot' : Real.sqrt ε ≤ ‖Complex.sqrt (w - (c : ℂ))‖ := hroot
    have hsA : D ≤ ‖Complex.sqrt (w - (A : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (ne_of_lt hAc) hεpos hεhalf hre
    have hs1 : D ≤ ‖Complex.sqrt (w - (1 : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
        (ne_of_gt (show c < 1 by linarith [hc1])) hεpos hεhalf hre
    have hsm1 : D ≤ ‖Complex.sqrt (w - (-1 : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        (ne_of_gt (show c < -1 from hc1)) hεpos hεhalf hre
    rw [hYnorm_common]
    have hperm : ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ =
        ‖Complex.sqrt (w - (c : ℂ))‖ * ‖Complex.sqrt (w - (A : ℂ))‖ *
          ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by ring
    rw [hperm]
    have heq : Real.sqrt ε * D ^ 3 = Real.sqrt ε * D * D * D := by ring
    rw [heq]
    gcongr
  · subst r
    have hroot' : Real.sqrt ε ≤ ‖Complex.sqrt (w - (-1 : ℂ))‖ := by simpa using hroot
    have hsA : D ≤ ‖Complex.sqrt (w - (A : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
        (ne_of_lt (lt_trans hAc hc1)) hεpos hεhalf hre
    have hsc : D ≤ ‖Complex.sqrt (w - (c : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
        (ne_of_lt hc1) hεpos hεhalf hre
    have hs1 : D ≤ ‖Complex.sqrt (w - (1 : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        (by norm_num) hεpos hεhalf hre
    rw [hYnorm_common]
    have hperm : ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ =
        ‖Complex.sqrt (w - (-1 : ℂ))‖ * ‖Complex.sqrt (w - (A : ℂ))‖ *
          ‖Complex.sqrt (w - (c : ℂ))‖ * ‖Complex.sqrt (w - (1 : ℂ))‖ := by ring
    rw [hperm]
    have heq : Real.sqrt ε * D ^ 3 = Real.sqrt ε * D * D * D := by ring
    rw [heq]
    gcongr
  · subst r
    have hroot' : Real.sqrt ε ≤ ‖Complex.sqrt (w - (1 : ℂ))‖ := by simpa using hroot
    have hsA : D ≤ ‖Complex.sqrt (w - (A : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
        (ne_of_lt (show A < 1 by linarith [lt_trans hAc hc1])) hεpos hεhalf hre
    have hsc : D ≤ ‖Complex.sqrt (w - (c : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))
        (ne_of_lt (show c < 1 by linarith [hc1])) hεpos hεhalf hre
    have hsm1 : D ≤ ‖Complex.sqrt (w - (-1 : ℂ))‖ :=
      sqrt_factor_ge_near_root hAc hc1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
        (by norm_num) hεpos hεhalf hre
    rw [hYnorm_common]
    have hperm : ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ =
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (A : ℂ))‖ *
          ‖Complex.sqrt (w - (c : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by ring
    rw [hperm]
    have heq : Real.sqrt ε * D ^ 3 = Real.sqrt ε * D * D * D := by ring
    rw [heq]
    gcongr

end CD005Cauchy

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma norm_contourFun_near_root_le {A c z r ε N : ℝ} {w : ℂ}
    (hAc : A < c) (hc1 : c < -1)
    (hr : r = A ∨ r = c ∨ r = -1 ∨ r = 1)
    (hεpos : 0 < ε) (hεhalf : ε ≤ rmin A c / 2)
    (hre : |w.re - r| ≤ ε) (hroot_dist : ε ≤ ‖w - (r : ℂ)‖)
    (hnum : ‖w - (c : ℂ)‖ ≤ N) (hzdist : 2 * ε ≤ |r - z|) :
    ‖contourFun A c z w‖ ≤
      (N / ((Real.sqrt (rmin A c / 2)) ^ 3 * (|r - z| / 2))) *
        (Real.sqrt ε)⁻¹ := by
  have hDpos : 0 < Real.sqrt (rmin A c / 2) :=
    Real.sqrt_pos.mpr (by linarith [rmin_pos hAc hc1])
  have hsεpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
  have hzdist_pos : 0 < |r - z| / 2 := by linarith [abs_nonneg (r - z)]
  have hNnonneg : 0 ≤ N := le_trans (norm_nonneg (w - (c : ℂ))) hnum
  have hYlow : Real.sqrt ε * (Real.sqrt (rmin A c / 2)) ^ 3 ≤ ‖Y A c w‖ :=
    norm_Y_near_root_lower hAc hc1 hr hεpos hεhalf hre hroot_dist
  have hYpos : 0 < ‖Y A c w‖ := by
    have hpos : 0 < Real.sqrt ε * (Real.sqrt (rmin A c / 2)) ^ 3 := by positivity
    exact lt_of_lt_of_le hpos hYlow
  have hwz : |r - z| / 2 ≤ ‖w - (z : ℂ)‖ := by
    have hrenorm : |w.re - z| ≤ ‖w - (z : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (w - (z : ℂ))
      have hre_eq : (w - (z : ℂ)).re = w.re - z := by simp
      rwa [hre_eq] at h
    have htri : |r - z| ≤ |r - w.re| + |w.re - z| := abs_sub_le r w.re z
    have hrw : |r - w.re| ≤ ε := by rw [abs_sub_comm]; exact hre
    have hsign : |r - z| - ε ≤ |w.re - z| := by linarith
    linarith
  have hwzpos : 0 < ‖w - (z : ℂ)‖ := lt_of_lt_of_le hzdist_pos hwz
  have hden : (Real.sqrt ε * (Real.sqrt (rmin A c / 2)) ^ 3) * (|r - z| / 2) ≤
      ‖Y A c w‖ * ‖w - (z : ℂ)‖ :=
    mul_le_mul hYlow hwz hzdist_pos.le hYpos.le
  have hfun : ‖contourFun A c z w‖ =
      ‖w - (c : ℂ)‖ / (‖Y A c w‖ * ‖w - (z : ℂ)‖) := by
    dsimp [contourFun, Fcomp]
    rw [norm_div, norm_div, div_div]
  have hdpos : 0 < (Real.sqrt ε * (Real.sqrt (rmin A c / 2)) ^ 3) * (|r - z| / 2) :=
    mul_pos (by positivity) hzdist_pos
  have hbound : ‖w - (c : ℂ)‖ / (‖Y A c w‖ * ‖w - (z : ℂ)‖) ≤
      N / ((Real.sqrt ε * (Real.sqrt (rmin A c / 2)) ^ 3) * (|r - z| / 2)) :=
    div_le_div₀ hNnonneg hnum hdpos hden
  rw [hfun]
  refine le_trans hbound ?_
  have hsqrtne : Real.sqrt ε ≠ 0 := hsεpos.ne'
  have hD3ne : (Real.sqrt (rmin A c / 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hDpos.ne'
  have hz2ne : |r - z| / 2 ≠ 0 := hzdist_pos.ne'
  have heq : N / ((Real.sqrt ε * (Real.sqrt (rmin A c / 2)) ^ 3) * (|r - z| / 2)) =
      (N / ((Real.sqrt (rmin A c / 2)) ^ 3 * (|r - z| / 2))) *
        (Real.sqrt ε)⁻¹ := by
    field_simp [hsqrtne, hD3ne, hz2ne]
  rw [heq]

end CD005Cauchy

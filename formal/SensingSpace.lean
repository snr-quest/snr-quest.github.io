import SensingReference
import Mathlib.Analysis.Fourier.LpSpace

/-!
Theorem 3, input class. An explicit complex spectrum for the original B09 input.
Angular frequency ω corresponds to Mathlib's ξ = ω / (2π). Prove pointwise
synthesis before passing to equivalence classes. Fourier support in L² is an
almost-everywhere property. The exhibited version is zero everywhere off band.
-/

open MeasureTheory Real FourierTransform SchwartzMap
noncomputable section
namespace ErrorSensing
set_option maxHeartbeats 110000

/-- Relate the continuous inverse integral to Mathlib's unitary L² operator.
    This does not assume that the time signal is integrable. -/
theorem inverse_ae {s : ℝ → ℂ} (hi1 : Integrable s) (hi2 : MemLp s 2) :
    ⇑(𝓕⁻ (hi2.toLp s) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ s := by
  have hc : Continuous (𝓕⁻ s) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ ℝ) Real.continuous_fourierChar
      (by simp; fun_prop) hi1
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hs
  have hgc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  let φ := hgc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hd)
  have hdist := congrArg (fun u : 𝓢'(ℝ, ℂ) => u φ)
    (Lp.fourierInv_toTemperedDistribution_eq (hi2.toLp s)).symm
  simp only [Lp.toTemperedDistribution_apply,TemperedDistribution.fourierInv_apply] at hdist
  have he : (∫ t, (𝓕⁻ φ) t • s t) = ∫ t, φ t • (𝓕⁻ s) t := by
    have hL : (-innerₗ ℝ).flip = -innerₗ ℝ := by ext; simp
    have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ:=volume) (L := -innerₗ ℝ)
      Real.continuous_fourierChar (by simp; fun_prop) φ.integrable hi1
    rw [hL] at hh
    rw [SchwartzMap.fourierInv_coe]
    exact hh
  have hm : (∫ t, (𝓕⁻ φ) t • hi2.toLp s t) = ∫ t, (𝓕⁻ φ) t • s t := by
    apply integral_congr_ae
    filter_upwards [hi2.coeFn_toLp] with t ht
    rw [ht]
  rw [hm,he] at hdist
  simp only [Complex.real_smul]
  simp only [smul_eq_mul] at hdist
  exact hdist

open scoped ComplexConjugate ENNReal
open Finset

abbrev CSignal := ℝ → ℂ
abbrev L2C := Lp ℂ 2 (volume : Measure ℝ)

/-- Mathlib uses cycles per unit time. The paper uses angular frequency. -/
def angular (ξ : ℝ) := 2 * π * ξ
def InBand (ξ : ℝ) := lo ≤ |angular ξ| ∧ |angular ξ| ≤ hi
def PW (Ω : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ z : L2C, (∀ᵐ t, z t = (f t : ℂ)) ∧
    ∀ᵐ ξ, Ω < |angular ξ| → (𝓕 z : L2C) ξ = 0

def K (t ξ : ℝ) : ℂ := Complex.exp ((angular ξ * t : ℝ) * Complex.I)
def mirror (s : CSignal) (ξ : ℝ) := conj (s (-ξ))

theorem K_int {s : CSignal} (hs : Integrable s) (t : ℝ) :
    Integrable (fun ξ => K t ξ * s ξ) := by
  have hh : Continuous (K t) := by unfold K angular; fun_prop
  refine hs.mono (hh.aestronglyMeasurable.mul hs.aestronglyMeasurable) ?_
  filter_upwards with ξ
  simp only [K, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,le_refl]

theorem mirror_mem {s : CSignal} {p : ℝ≥0∞} (hs : MemLp s p) :
    MemLp (mirror s) p := by
  have hn := hs.comp_measurePreserving (Measure.measurePreserving_neg volume)
  refine hn.mono (Complex.continuous_conj.comp_aestronglyMeasurable hn.aestronglyMeasurable) ?_
  filter_upwards with ξ
  simp [mirror]

theorem synth {s : CSignal} (hs : Integrable s) (t : ℝ) :
    𝓕⁻ (fun ξ => s ξ + mirror s ξ) t = ((2 * (∫ ξ, K t ξ * s ξ).re : ℝ) : ℂ) := by
  have hm := memLp_one_iff_integrable.mp (mirror_mem (memLp_one_iff_integrable.mpr hs))
  have hmir : (∫ ξ, K t ξ * mirror s ξ) = conj (∫ ξ, K t ξ * s ξ) := by
    rw [← integral_neg_eq_self (fun ξ => K t ξ * mirror s ξ) volume,← integral_conj]
    apply integral_congr_ae
    filter_upwards with ξ
    unfold K
    rw [map_mul,← Complex.exp_conj]; simp [mirror,angular, show conj (2:ℂ) = 2 from map_ofNat _ _]
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply,smul_eq_mul]
  have hk (ξ : ℝ) : Complex.exp (((2*π*(ξ*t):ℝ):ℂ)*Complex.I) = K t ξ := by
    unfold K angular
    ring_nf
  simp only [hk,mul_add]
  rw [integral_add (K_int hs t) (K_int hm t),hmir,Complex.add_conj]

def D : ℝ := d / (2 * π)
def mid (j : ℕ) := freq j / (2 * π)
def J (j : ℕ) := Set.Ioc (mid j + D * (-1)) (mid j + D * 1)
def coord (j : ℕ) (ξ : ℝ) := (ξ - mid j) / D

theorem Dpos : 0 < D := by unfold D d u; positivity

theorem toAngular (j : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (-1:ℝ) 1) :
    angular (mid j + D*r) = v j r := by
  have hc : cut r = r := max_eq_right (le_min hr.1 (by norm_num)) |>.trans (min_eq_left hr.2)
  unfold angular mid D v
  rw [hc]
  field_simp

theorem coord_inv (j : ℕ) (r : ℝ) : coord j (mid j + D*r) = r := by
  unfold coord
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ Dpos.ne']

theorem band_ok (j : ℕ) (hj : j < 31) (ξ : ℝ) (hξ : ξ ∈ J j) : InBand ξ := by
  have hr : coord j ξ ∈ Set.Icc (-1:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hξ
    unfold coord
    exact ⟨(le_div_iff₀ Dpos).mpr (by linarith),(div_le_iff₀ Dpos).mpr (by linarith)⟩
  have he : mid j + D * coord j ξ = ξ := by
    unfold coord
    rw [mul_div_cancel₀ _ Dpos.ne']
    ring
  have hs := support j hj (coord j ξ)
  have hl := sampling.2.2.1
  unfold InBand
  rw [← he, toAngular j _ hr, abs_of_pos (hs.1.trans_le hs.2.1)]
  refine ⟨le_trans ?_ hs.2.1, hs.2.2⟩
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hl.le]

def amp (b : ℝ) (j : ℕ) (r : ℝ) : ℂ :=
  (gain j r : ℂ) * ((if j = 0 then 1/8 else 0) - (b*(-1:ℝ)^j:ℝ)*Complex.I) /
    ((4*D*cap : ℝ) : ℂ)

def slab (b : ℝ) (j : ℕ) : CSignal := (J j).indicator fun ξ => amp b j (coord j ξ)
def positive (b : ℝ) (ξ : ℝ) := ∑ j ∈ range 31, slab b j ξ
def spectrum (b : ℝ) (ξ : ℝ) := positive b ξ + mirror (positive b) ξ

theorem slab_mem (b : ℝ) (j : ℕ) (hj : j < 31) (p : ℝ≥0∞) : MemLp (slab b j) p := by
  have hc : Continuous fun ξ => amp b j (coord j ξ) := by
    have := cont_gain j hj
    unfold amp coord
    split <;> fun_prop
  unfold slab J
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=mid j + D * (-1)) (b:=mid j + D * 1)).exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
  exact hC ξ ⟨hξ.1.le,hξ.2⟩

theorem positive_mem (b : ℝ) (p : ℝ≥0∞) : MemLp (positive b) p :=
  memLp_finsetSum _ fun j hj => slab_mem b j (mem_range.mp hj) p

theorem spectrum_mem (b : ℝ) (p : ℝ≥0∞) : MemLp (spectrum b) p :=
  (positive_mem b p).add (mirror_mem (positive_mem b p))

theorem spectrum_zero (b ξ : ℝ) (hout : ¬ InBand ξ) : spectrum b ξ = 0 := by
  have hz (x : ℝ) (hx : ¬ InBand x) : positive b x = 0 := by
    apply sum_eq_zero
    intro j hj
    exact Set.indicator_of_notMem (show x ∉ J j from fun hv => hx (band_ok _ (mem_range.mp hj) _ hv)) _
  have hn : ¬ InBand (-ξ) := by simpa [InBand,angular] using hout
  simp [spectrum,mirror,hz _ hout,hz _ hn]

theorem mode_real (b : ℝ) (j : ℕ) (r t : ℝ) (hr : r ∈ Set.Icc (-1:ℝ) 1) :
    (K t (mid j + D*r) * amp b j (coord j (mid j+D*r))).re = wave b j r t / (4*D*cap) := by
  rw [coord_inv]
  unfold K amp wave
  rw [toAngular j r hr,← mul_div_assoc,Complex.div_ofReal_re]
  by_cases hj : j = 0 <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      ite_eq_left,hj] <;> norm_num <;> ring

theorem slab_real (b : ℝ) (j : ℕ) (t : ℝ) :
    (∫ ξ, (K t ξ * slab b j ξ).re) = (∫ r in (-1:ℝ)..1, wave b j r t) / (4*cap) := by
  let F := fun ξ => (K t ξ * amp b j (coord j ξ)).re
  have he : (fun ξ => (K t ξ * slab b j ξ).re) = (J j).indicator F := by
    funext ξ
    by_cases hx : ξ ∈ J j <;> simp [slab,F,hx]
  have hd := Dpos
  rw [he,integral_indicator (show MeasurableSet (J j) from measurableSet_Ioc)]
  unfold J
  rw [← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.smul_integral_comp_add_mul,smul_eq_mul]
  have hh : (∫ r in (-1:ℝ)..1, F (mid j + D*r)) =
      ∫ r in (-1:ℝ)..1, wave b j r t / (4*D*cap) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro r hr
    exact mode_real b j r t hr
  rw [hh,intervalIntegral.integral_div]
  have := cap_pos
  field_simp

theorem synth_input (b t : ℝ) : 𝓕⁻ (spectrum b) t = (input b t : ℂ) := by
  have hi1 := memLp_one_iff_integrable.mp (positive_mem b 1)
  unfold spectrum
  rw [synth hi1 t]
  congr 1
  have hh (j : ℕ) (hj : j ∈ range 31) :=
    K_int (memLp_one_iff_integrable.mp (slab_mem b j (mem_range.mp hj) 1)) t
  unfold positive input avg packet
  simp only [mul_sum]
  rw [integral_finsetSum _ hh, Complex.re_sum]
  have hw (j : ℕ) (hj : j ∈ range 31) :
      IntervalIntegrable (fun r => wave b j r t) volume (-1) 1 :=
    ((cont_wave b j (mem_range.mp hj)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hw]
  have hm (j : ℕ) (hj : j ∈ range 31) :
      (∫ ξ, K t ξ * slab b j ξ).re = (∫ r in (-1:ℝ)..1, wave b j r t) / (4*cap) :=
    (Complex.reCLM.integral_comp_comm (hh j hj)).symm.trans (slab_real b j t)
  rw [sum_congr rfl hm,← Finset.sum_div]
  ring

def Fspec (b : ℝ) : L2C := (spectrum_mem b 2).toLp (spectrum b)
def representative (b : ℝ) : L2C := 𝓕⁻ (Fspec b)

theorem time_ae (b : ℝ) : ∀ᵐ t, representative b t = (input b t : ℂ) := by
  filter_upwards [inverse_ae (memLp_one_iff_integrable.mp (spectrum_mem b 1))
    (spectrum_mem b 2)] with t ht
  exact ht.trans (synth_input b t)

theorem transform_ae (b : ℝ) :
    (⇑(𝓕 (representative b) : L2C) : CSignal) =ᵐ[volume] spectrum b := by
  unfold representative
  rw [fourier_fourierInv_eq]
  exact (spectrum_mem b 2).coeFn_toLp

theorem away (b : ℝ) : ∀ᵐ ξ, ¬ InBand ξ → (𝓕 (representative b) : L2C) ξ = 0 := by
  filter_upwards [transform_ae b] with ξ he
  exact fun hn => he.trans (spectrum_zero b ξ hn)

theorem membership (b : ℝ) : PW hi (input b) := by
  refine ⟨representative b,time_ae b,?_⟩
  filter_upwards [away b] with ξ he
  exact fun hn => he fun hmem => hn.not_ge hmem.2

theorem finite_energy (b : ℝ) : MemLp (input b) 2 := by
  have hm : MemLp (fun t => (input b t : ℂ)) 2 :=
    (Lp.memLp (representative b)).ae_eq (time_ae b)
  exact (hm.norm).of_le (by exact (Complex.continuous_re.comp_aestronglyMeasurable
    hm.aestronglyMeasurable)) (by filter_upwards with t; simp)

end ErrorSensing
end

#print axioms ErrorSensing.inverse_ae
#print axioms ErrorSensing.spectrum_mem
#print axioms ErrorSensing.spectrum_zero
#print axioms ErrorSensing.synth_input
#print axioms ErrorSensing.time_ae
#print axioms ErrorSensing.transform_ae
#print axioms ErrorSensing.away
#print axioms ErrorSensing.membership
#print axioms ErrorSensing.finite_energy

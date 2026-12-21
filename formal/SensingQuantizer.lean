import SensingReference

/-!
B09 and equations (2)–(6). The projection uses the cell containing t, including
its left endpoint. Each code is one of 512 indices. Both inputs use the same
range. Bound the analog residual at every real time, then the midpoint error.
-/

open Real MeasureTheory Finset
noncomputable section
namespace ErrorSensing
set_option maxHeartbeats 300000

/- A direct Lipschitz bound for this pair suffices for the continuous
   quantization hypothesis. No general Bernstein theorem is assumed. -/
def rate (j : ℕ) := bound j * (freq j+d) * ((if j=0 then 1/8 else 0) + 1)

set_option maxHeartbeats 2000000 in
theorem rates : ∑ j ∈ range 31, rate j ≤ 0.15 := by
  norm_num [rate,bound,freq,u,d,sum_range_succ]

theorem wave_rate (b : ℝ) (hb : |b| = 1) (j : ℕ) (hj : j < 31) (r x y : ℝ) :
    |wave b j r x - wave b j r y| ≤ rate j * |x-y| := by
  have hs := support j hj r
  have hp := hs.1.trans_le hs.2.1
  have hg := gain_est j hj r
  have hm : v j r ≤ freq j + d := by
    unfold v
    have hd : 0 < d := by unfold d u; norm_num
    exact add_le_add_right (mul_le_of_le_one_right hd.le (abs_le.mp (cut_bound r)).2) _
  have ht : |v j r*x-v j r*y| ≤ (freq j+d)*|x-y| := by
    rw [← mul_sub,abs_mul,abs_of_pos hp]
    gcongr
  have hsin := (abs_sin_sub_sin_le (v j r*x) (v j r*y)).trans ht
  have hcos := (abs_cos_sub_cos_le (v j r*x) (v j r*y)).trans ht
  have hi : |(if j=0 then cos (v j r*x)/8 else 0) - (if j=0 then cos (v j r*y)/8 else 0)| ≤
      (if j=0 then 1/8 else 0) * ((freq j+d)*|x-y|) := by
    split
    · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
      linarith
    · simp
  unfold wave rate
  rw [← mul_sub,abs_mul,abs_of_pos hg.1,add_sub_add_comm,← mul_sub]
  refine (mul_le_mul hg.2 (abs_add_le _ _) (abs_nonneg _) (hg.1.le.trans hg.2)).trans ?_
  rw [abs_mul (b * _), abs_mul b, abs_pow, hb,abs_neg,abs_one,one_pow,one_mul,one_mul]
  have hh := add_le_add hi hsin
  linarith [mul_le_mul_of_nonneg_left hh (hg.1.le.trans hg.2)]

theorem input_rate (b : ℝ) (hb : |b| = 1) (x y : ℝ) :
    |input b x - input b y| ≤ 0.15 * |x-y| / cap := by
  unfold input
  rw [← sub_div,abs_div,abs_of_pos cap_pos,avg_sub (cont_packet_r b x) (cont_packet_r b y)]
  apply div_le_div_of_nonneg_right _ cap_pos.le
  refine avg_bound ((cont_packet_r _ _).sub (cont_packet_r _ _)) ?_
  intro r
  unfold packet
  rw [Pi.sub_apply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right rates (abs_nonneg _))
  rw [sum_mul]
  exact sum_le_sum (fun j hj => wave_rate b hb j (mem_range.mp hj) r x y)

def peak (b : ℝ) := ⨆ t : ℝ, |input b t|

theorem peak_ge (b : ℝ) (hb : |b| = 1) (t : ℝ) : |input b t| ≤ peak b := by
  have hh : BddAbove (Set.range fun t => |input b t|) := by
    use 1
    rintro _ ⟨s,rfl⟩
    exact normalized _ hb _
  exact le_ciSup hh t

theorem shared_peak : peak 1 = peak (-1) := by
  apply le_antisymm
  · apply ciSup_le
    intro t
    simpa only [← reversal,neg_neg] using peak_ge (-1) (by norm_num) (-t)
  · apply ciSup_le
    intro t
    rw [← reversal]
    exact peak_ge _ (by norm_num) _

theorem peak_bounds (b : ℝ) (hb : |b| = 1) :
    0.45 / cap ≤ peak b ∧ peak b ≤ 1.37 / cap := by
  have hc := cap_pos
  refine ⟨?_,ciSup_le (fun t => envelope _ hb t)⟩
  have hp : 0 < T := by unfold T; positivity
  have ht : 16*T ≤ |16*T| := le_abs_self _
  have he : |16*T| ≤ 30*T := by rw [abs_of_pos (by positivity : 0 < 16*T)]; linarith
  have hz := separation (16*T) he (region _ ht he)
  rw [abs_mul,abs_of_pos hc,← div_le_iff₀' hc] at hz
  have ha := hz.trans (abs_sub _ _)
  have h1 := peak_ge 1 (by norm_num) (16*T)
  have h2 := peak_ge (-1) (by norm_num) (16*T)
  have hd : 0.45 / cap * 2 ≤ 0.91 / cap := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) hc.le
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with rfl|rfl <;> linarith [shared_peak]

def index (t : ℝ) := ⌊t/h+1/2⌋
def centerAt (t : ℝ) := (index t:ℝ)*h
def project (b t : ℝ) :=
  (∫ x in (centerAt t - h/2)..(centerAt t + h/2), input b x) / h
def analog (b t : ℝ) := input b t - project b t

theorem hpos : 0 < h := by unfold h; positivity
theorem cell_index (t : ℝ) : centerAt t - h/2 ≤ t ∧ t < centerAt t + h/2 := by
  have he := div_mul_cancel₀ t hpos.ne'
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t/h+1/2)) hpos.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t/h+1/2)) hpos
  unfold centerAt index
  constructor <;> linarith

theorem projected_mean (b t : ℝ) : project b t = cell (input b) (centerAt t) := by
  unfold project cell avg
  rw [show centerAt t - h/2 = centerAt t + h/2 * (-1) by ring,
    show centerAt t + h/2 = centerAt t + h/2 * 1 by ring,
    ← intervalIntegral.smul_integral_comp_add_mul,smul_eq_mul]
  simp_rw [mul_comm (h/2)]
  have := hpos
  field_simp
  apply intervalIntegral.integral_congr
  intro r _
  ring_nf

theorem aligned (m : ℤ) : centerAt (m*T) = m*T := by
  have he : (m:ℝ)*T/h+1/2 = ((16*m:ℤ):ℝ)+1/2 := by
    rw [sampling.1]
    have := hpos
    push_cast
    field_simp
  unfold centerAt index
  rw [he, Int.floor_intCast_add]
  norm_num
  rw [sampling.1]
  ring

theorem at_sample (b : ℝ) (m : ℤ) : analog b (m*T) = residual b (m*T) := by
  unfold analog residual
  rw [projected_mean,aligned]

theorem cont_input (b : ℝ) : Continuous (input b) := by
  have hc : Continuous (Function.uncurry (fun t r : ℝ => packet b r t)) :=
    cont_comp b continuous_snd continuous_fst
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun t r : ℝ => packet b r t) hc (-1) 1).div_const 2).div_const _

def radius := h * hi * peak 1 / 2

theorem peak_eq (b : ℝ) (hb : |b| = 1) : peak b = peak 1 := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with rfl|rfl
  · rfl
  · exact shared_peak.symm

theorem radius_pos : 0 < radius := by
  have hh := hpos
  have hw : 0 < hi := by unfold hi d u; norm_num
  have hc := cap_pos
  have hp : 0 < peak 1 := lt_of_lt_of_le (by positivity) (peak_bounds 1 (by norm_num)).1
  unfold radius
  positivity

theorem no_clipping (b : ℝ) (hb : |b| = 1) (t : ℝ) : |analog b t| ≤ radius := by
  have hh := hpos
  have hc := cap_pos
  have hw : 1 < hi := by unfold hi d u; norm_num
  have hd : 0.15 * h / cap ≤ radius := by
    have he := mul_le_mul_of_nonneg_left (peak_bounds 1 (by norm_num)).1
      (show 0 ≤ h*hi from mul_nonneg hh.le (by linarith))
    unfold radius
    refine le_trans ?_ (div_le_div_of_nonneg_right he (by norm_num))
    field_simp
    nlinarith
  apply le_trans _ hd
  rw [show analog b t = input b t - cell (input b) (centerAt t) by rw [← projected_mean]; rfl]
  have h0 : avg (fun _ => input b t) = input b t := by
    unfold avg
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  let f := fun s : ℝ => input b (centerAt t + s*(h/2))
  have hf : Continuous f := (cont_input b).comp (by fun_prop : Continuous fun s : ℝ => centerAt t + s*(h/2))
  change |input b t - avg f| ≤ _
  rw [← h0,avg_sub continuous_const hf]
  let g := fun s : ℝ => input b t - f (cut s)
  have hg : Continuous g := by
    have hcut : Continuous cut := by unfold cut; fun_prop
    exact continuous_const.sub (hf.comp hcut)
  have he : avg (fun s => input b t - f s) = avg g := by
    apply avg_congr
    intro r hr
    unfold g
    rw [show cut r = r by unfold cut; rw [min_eq_left hr.2,max_eq_right hr.1]]
  rw [he]
  apply avg_bound hg
  intro r
  apply (input_rate b hb t (centerAt t + cut r*(h/2))).trans
  apply div_le_div_of_nonneg_right _ hc.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ha := cell_index t
  have hr := mul_le_mul_of_nonneg_right (abs_le.mp (cut_bound r)).2 hh.le
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp (cut_bound r)).1 hh.le
  exact abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩

/-- A common 9-bit uniform quantizer. Clamp the upper endpoint to bin 511. -/
def position (R x : ℝ) := (x+R)*256/R
def code (R x : ℝ) : Fin 512 :=
  ⟨min ⌊position R x⌋₊ 511, Nat.lt_succ_of_le (min_le_right _ _)⟩
def midpoint (R : ℝ) (i : Fin 512) := (((i.val:ℝ) + 1/2) / 256 - 1) * R

theorem bin_error {R x : ℝ} (hp : 0 < R) (hx : |x| ≤ R) :
    |midpoint R (code R x) - x| ≤ R/512 := by
  have ha := abs_le.mp hx
  have h1 : 0 ≤ position R x := div_nonneg (by linarith [ha.1]) hp.le
  have h2 : position R x ≤ 512 := (div_le_iff₀ hp).2 (by linarith [ha.2])
  have hi : ((code R x).val:ℝ) ≤ position R x := by
    unfold code
    simp only [Nat.cast_min]
    exact (min_le_left _ _).trans (Nat.floor_le h1)
  have hj : position R x ≤ ((code R x).val:ℝ)+1 := by
    unfold code
    simp only [Nat.cast_min]
    rw [min_add]
    apply le_min (Nat.lt_floor_add_one _).le
    norm_num
    exact h2
  have he := (le_div_iff₀ hp).mp hi
  have hf := (div_le_iff₀ hp).mp hj
  unfold midpoint
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem eq_six (b : ℝ) (hb : |b| = 1) (t : ℝ) :
    |midpoint radius (code radius (analog b t)) - analog b t| ≤
      2⁻¹ ^ (9+1:ℕ) * h * hi * peak b := by
  rw [peak_eq b hb]
  apply le_trans (bin_error radius_pos (no_clipping b hb t))
  unfold radius
  norm_num
  linarith

abbrev SampleIndex := {m : ℤ // |m| ≤ 30}
abbrev Data9 := SampleIndex → Fin 512

def measured (b : ℝ) (m : SampleIndex) := code radius (analog b (m.val*T))

theorem measured_equal : measured 1 = measured (-1) := by
  funext m
  unfold measured
  rw [at_sample, at_sample, identical _ m.property]

def denom (ω : ℝ) := √(1 - |Real.sinc (ω*h/2)|^2)
def frequencies := {ω : ℝ | lo ≤ |ω| ∧ |ω| ≤ hi}
def minDenom := sInf (denom '' frequencies)

theorem denom_eq (ω : ℝ) (hw : ω ∈ frequencies) :
    denom ω = √(q |ω| * (2 - q |ω|)) := by
  have hp := sampling.2.2.1.trans_le hw.1
  have hh := hpos
  have he : Real.sinc (ω*h/2) = Real.sinc (|ω| *h/2) := by
    rcases le_total 0 ω with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,neg_mul,neg_div,Real.sinc_neg]
  unfold denom q
  rw [he,Real.sinc_of_ne_zero (by positivity : |ω| *h/2 ≠ 0),sq_abs]
  congr 1
  ring

theorem exact_min : minDenom = √(c*(2-c)) := by
  apply IsLeast.csInf_eq
  constructor
  · have hl : lo ∈ frequencies := by
      change lo ≤ |lo| ∧ |lo| ≤ hi
      rw [abs_of_pos sampling.2.2.1]
      exact ⟨le_rfl, by unfold lo hi d u; norm_num⟩
    refine ⟨lo,hl,?_⟩
    rw [denom_eq _ hl, abs_of_pos sampling.2.2.1]
    rfl
  · rintro y ⟨ω,hw,rfl⟩
    rw [denom_eq _ hw]
    exact Real.sqrt_le_sqrt (denominator_min hw.1 hw.2)

def rhs (p : ℝ) := (2:ℝ)⁻¹ ^ (9+1:ℕ) * h * hi / minDenom * p

theorem factor_eq (p : ℝ) : rhs p = factor * p := by
  unfold rhs factor
  rw [exact_min]
  congr 1
  norm_num
  ring

theorem within_budget (b : ℝ) (hb : |b| = 1) {L : ℝ} (hl : 0 ≤ L)
    (he : √L / √61 ≤ rhs (peak b)) : L ≤ budget := by
  rw [factor_eq] at he
  have hm := he.trans (mul_le_mul_of_nonneg_left (peak_bounds _ hb).2 factor_bounds.1.le)
  have hs := (div_le_iff₀ (by positivity : 0 < √(61:ℝ))).mp hm
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg L) hs 2
  rw [Real.sq_sqrt hl,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 61),mul_comm] at hh
  exact hh

theorem parameters : 0 < h ∧ 0 < T ∧ T < π / hi ∧ T/h = 16 ∧
    0 < lo ∧ lo < hi ∧ window.card = 61 ∧ 2^9 = (512:ℕ) ∧ 0 < minDenom := by
  have hc := factor_bounds.1
  unfold factor at hc
  refine ⟨hpos,by unfold T; positivity,sampling.2.1,?_,sampling.2.2.1,
    by unfold lo hi d u; norm_num,by decide,by decide,?_⟩
  · rw [sampling.1,mul_div_cancel_right₀ _ hpos.ne']
  · rw [exact_min]
    exact (Real.sqrt_nonneg _).lt_of_ne (by intro h0; rw [← h0] at hc; simp at hc)

end ErrorSensing
end

#print axioms ErrorSensing.peak_bounds
#print axioms ErrorSensing.shared_peak
#print axioms ErrorSensing.cell_index
#print axioms ErrorSensing.projected_mean
#print axioms ErrorSensing.at_sample
#print axioms ErrorSensing.no_clipping
#print axioms ErrorSensing.bin_error
#print axioms ErrorSensing.eq_six
#print axioms ErrorSensing.measured_equal
#print axioms ErrorSensing.exact_min
#print axioms ErrorSensing.factor_eq
#print axioms ErrorSensing.within_budget
#print axioms ErrorSensing.parameters

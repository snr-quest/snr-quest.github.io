import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases


/-!
SP-001, B09. Angular frequencies, normalized band and cell coordinates.
Read alongside THM3.zh.md. The input is a finite sum of explicit band integrals.
The budget uses the proved envelope, possibly larger than the actual peak.
The decoder sees exactly the restricted vector, with no side information.
The analysis does not assume injectivity, Plancherel or an infinite sample set.
-/
open Real Finset MeasureTheory
noncomputable section
namespace ErrorSensing
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def T : ℝ := 2 * π / 3
def h : ℝ := π / 24
def u : ℝ := 3 / 124
def d : ℝ := u / 1000
def lo : ℝ := u - d
def hi : ℝ := 61 * u + d
def freq (j : ℕ) : ℝ := (2*j+1)*u
def q (v : ℝ) : ℝ := 1 - sin (v*h/2) / (v*h/2)
def c : ℝ := q lo

theorem sampling : T = 16*h ∧ T < π / hi ∧ 0 < lo ∧ hi < 3/2 := by
  unfold T h hi lo d u
  refine ⟨by ring, (lt_div_iff₀ (by norm_num)).2 ?_, by norm_num, by norm_num⟩
  linarith [pi_pos]

def oddSum (x : ℝ) : ℝ := ∑ j ∈ range 31, (-1:ℝ)^j * sin ((2*(j:ℝ)+1)*x)

theorem telescope (x : ℝ) : 2 * cos x * oddSum x = sin (62*x) := by
  let F (j : ℕ) : ℝ := (-1:ℝ)^j * sin (2*j*x)
  unfold oddSum
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range 31, (F j - F (j+1)) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [F, Nat.cast_add,Nat.cast_one,pow_succ]
      rw [show 2*(j:ℝ)*x = (2*j+1)*x-x by ring,
          show 2*((j:ℝ)+1)*x = (2*j+1)*x+x by ring, sin_sub, sin_add]
      ring
    _ = _ := by rw [sum_range_sub']; norm_num [F]

theorem finite_null (m : ℤ) (hm : |m| ≤ 30) : oddSum (u*(m*T)) = 0 := by
  have hm' : |(m:ℝ)| ≤ 30 := by exact_mod_cast hm
  have hn := mul_le_mul_of_nonneg_right (abs_le.mp hm').1 pi_pos.le
  have hp := mul_le_mul_of_nonneg_right (abs_le.mp hm').2 pi_pos.le
  have hc : 0 < cos (u*(m*T)) := by
    apply cos_pos_of_mem_Ioo
    unfold u T
    constructor <;> linarith [pi_pos]
  have ht := telescope (u*(m*T))
  rw [show 62*(u*((m:ℝ)*T)) = m*π by unfold u T; ring, sin_int_mul_pi] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

theorem extra_mode : oddSum (u*(31*T)) = 31 := by
  rw [show u*(31*T) = π/2 by unfold u T; ring]
  unfold oddSum
  calc
    _ = ∑ _j ∈ range 31, (1:ℝ) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show (2*(j:ℝ)+1)*(π/2) = π/2+j*π by ring, sin_add_nat_mul_pi, sin_pi_div_two]
      rw [mul_one, ← mul_pow]
      norm_num
    _ = _ := by simp

theorem q_est {v : ℝ} (hv : 0 < v) (hm : v ≤ hi) :
    999/1000 * (v*h/2)^2 / 6 ≤ q v ∧ q v ≤ (v*h/2)^2 / 6 := by
  let x := v*h/2
  have hh : 0 < h := by unfold h; positivity
  have hx : 0 < x := by unfold x; positivity
  have hs : x ≤ 1/10 := by
    have hv' := sampling.2.2.2
    have hh' : h < 3.15/24 := by unfold h; linarith [pi_lt_d2]
    unfold x
    nlinarith [mul_le_mul_of_nonneg_right (hm.trans hv'.le) hh.le]
  have he := sin_bound (x:=x) (by rw [abs_of_pos hx]; linarith)
  rw [abs_of_pos hx] at he
  change _ ≤ 1 - sin x / x ∧ 1 - sin x / x ≤ _
  change 999/1000*x^2/6 ≤ _ ∧ _ ≤ x^2/6
  constructor
  · rw [le_sub_comm,div_le_iff₀ hx]
    have hhx : x^2 ≤ 1/100 := by nlinarith
    linarith [show 0 < x^3 by positivity, le_of_abs_le he, mul_le_mul_of_nonneg_right hhx (show 0 ≤ x^3 by positivity)]
  · rw [sub_le_comm,le_div_iff₀ hx]
    linarith [sin_gt_sub_cube hx]

theorem q_pos {v : ℝ} (hv : 0 < v) (hm : v ≤ hi) : 0 < q v := by
  have hh : 0 < h := by unfold h; positivity
  exact lt_of_lt_of_le (by positivity) (q_est hv hm).1

def cut (r : ℝ) : ℝ := max (-1) (min r 1)
def v (j : ℕ) (r : ℝ) := freq j + d * cut r

theorem cut_bound (r : ℝ) : |cut r| ≤ 1 := by
  unfold cut
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem support (j : ℕ) (hj : j < 31) (r : ℝ) :
    0 < (2*j+1:ℝ)*lo ∧ (2*j+1:ℝ)*lo ≤ v j r ∧ v j r ≤ hi := by
  have hj' : (j:ℝ) ≤ 30 := by exact_mod_cast (show j ≤ 30 by omega)
  have hl := abs_le.mp (cut_bound r)
  unfold v freq lo hi d u
  have hj0 : 0 ≤ (j:ℝ) := by positivity
  constructor
  · positivity
  constructor <;> linarith [hl.1,hl.2]

def gain (j : ℕ) (r : ℝ) : ℝ := c / q (v j r)
def bound (j : ℕ) : ℝ := 1.002 / (2*(j:ℝ)+1)^2

theorem gain_est (j : ℕ) (hj : j < 31) (r : ℝ) :
    0 < gain j r ∧ gain j r ≤ bound j := by
  obtain ⟨ha,hb,hg⟩ := support j hj r
  have hh : 0 < h := by unfold h; positivity
  have hl : lo ≤ hi := by unfold lo hi d u; norm_num
  have hc := q_est sampling.2.2.1 hl
  have hp := q_pos (ha.trans_le hb) hg
  have hx := (q_est (ha.trans_le hb) hg).1
  have hq : 0 < c := q_pos sampling.2.2.1 hl
  unfold gain bound
  refine ⟨by positivity, (div_le_div_iff₀ hp (by positivity)).2 ?_⟩
  unfold c
  have he := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb (show 0 ≤ h by positivity)) 2
  linarith [mul_le_mul_of_nonneg_right hc.2 (sq_nonneg (2*(j:ℝ)+1)),
    sq_nonneg (v j r*h/2)]

theorem lead (r : ℝ) : 0.995 ≤ gain 0 r := by
  obtain ⟨ha,hb,hg⟩ := support 0 (by decide) r
  have hh : 0 < h := by unfold h; positivity
  have hl : lo ≤ hi := by unfold lo hi d u; norm_num
  have hc := (q_est sampling.2.2.1 hl).1
  have hp := q_pos (ha.trans_le hb) hg
  have hx := (q_est (ha.trans_le hb) hg).2
  have hv : v 0 r ≤ u+d := by
    unfold v freq d u
    norm_num
    linarith [(abs_le.mp (cut_bound r)).2]
  have hv0 := ha.trans_le hb
  have he := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hv hh.le) 2
  unfold gain c
  rw [le_div_iff₀ hp]
  unfold lo d u at *
  linarith [sq_nonneg h]

theorem tail : ∑ i ∈ range 30, bound (i+1) ≤ 0.235 := by
  norm_num [bound, sum_range_succ]

def cap : ℝ := 1/8 + ∑ j ∈ range 31, gain j (-1)

theorem cap_pos : 0 < cap := by
  unfold cap
  exact add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg fun j hj =>
    (gain_est j (mem_range.mp hj) _).1.le)

def avg (f : ℝ → ℝ) := (∫ r in (-1:ℝ)..1, f r) / 2

theorem avg_congr {f g : ℝ → ℝ} (he : ∀ r ∈ Set.Icc (-1:ℝ) 1, f r = g r) :
    avg f = avg g := by
  unfold avg
  rw [intervalIntegral.integral_congr (show Set.EqOn f g (Set.uIcc (-1:ℝ) 1) by
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]; exact he)]

theorem avg_bound {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ}
    (hbound : ∀ r, |f r| ≤ a) : |avg f| ≤ a := by
  have le : (-1:ℝ) ≤ 1 := by norm_num
  have hm := intervalIntegral.integral_mono_on (μ:=volume) le (hf.intervalIntegrable _ _)
    ((continuous_const (y:=a)).intervalIntegrable _ _) fun r _ => (abs_le.mp (hbound r)).2
  have hl := intervalIntegral.integral_mono_on (μ:=volume) le
    ((continuous_const (y:=-a)).intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    fun r _ => (abs_le.mp (hbound r)).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm hl
  unfold avg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem avg_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    avg (fun s => avg (f s)) = avg (fun r => avg (fun s => f s r)) := by
  let I := Set.Icc (-1:ℝ) 1
  have hi : Integrable (Function.uncurry f) ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have he := integral_integral_swap (f:=f) hi
  unfold I at he
  simp only [integral_Icc_eq_integral_Ioc] at he
  unfold avg
  simp only [intervalIntegral.integral_div,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp only [integral_div, he]

def wave (b : ℝ) (j : ℕ) (r t : ℝ) :=
  gain j r * ((if j=0 then cos (v j r*t)/8 else 0) + b*(-1)^j*sin (v j r*t))

def packet (b r t : ℝ) := ∑ j ∈ range 31, wave b j r t
def input (b t : ℝ) := avg (fun r => packet b r t) / cap
def cell (f : ℝ → ℝ) (t : ℝ) := avg (fun s => f (t + s*(h/2)))
def residual (b t : ℝ) := input b t - cell (input b) t

theorem cont_v (j : ℕ) : Continuous (v j) := by unfold v cut; fun_prop
theorem cont_gain (j : ℕ) (hj : j < 31) : Continuous (gain j) := by
  have hv (r : ℝ) : 0 < v j r := (support j hj r).1.trans_le (support j hj r).2.1
  have hh : 0 < h := by unfold h; positivity
  have hc : Continuous fun r => v j r*h/2 := by have := cont_v j; fun_prop
  unfold gain
  refine continuous_const.div ?_ (fun r => (q_pos (hv r) (support j hj r).2.2).ne')
  exact continuous_const.sub ((Real.continuous_sin.comp hc).div hc (fun r => by change v j r*h/2 ≠ 0; have := hv r; positivity))

theorem cont_wave (b : ℝ) (j : ℕ) (hj : j < 31) :
    Continuous fun p : ℝ × ℝ => wave b j p.1 p.2 := by
  have hg := cont_gain j hj
  have hv := cont_v j
  unfold wave
  split <;> fun_prop

theorem cont_packet (b : ℝ) :
    Continuous fun p : ℝ × ℝ => packet b p.1 p.2 := by
  exact continuous_finsetSum _ fun j hj => cont_wave b j (mem_range.mp hj)

theorem cell_trig (y x : ℝ) (hx : 0 < x) :
    avg (fun s => sin (y + s*x)) = sin y * (sin x / x) ∧
    avg (fun s => cos (y + s*x)) = cos y * (sin x / x) := by
  have hc : Continuous (fun s : ℝ => cos (s*x)) := by fun_prop
  have hs : Continuous (fun s : ℝ => sin (s*x)) := by fun_prop
  unfold avg
  simp only [sin_add,cos_add]
  rw [intervalIntegral.integral_add (f:=fun s => sin y*cos (s*x)) (g:=fun s => cos y*sin (s*x))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (f:=fun s => cos y*cos (s*x)) (g:=fun s => sin y*sin (s*x))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right cos hx.ne', intervalIntegral.integral_comp_mul_right sin hx.ne',
    integral_cos,integral_sin,smul_eq_mul,neg_one_mul,one_mul,sin_neg,cos_neg]
  constructor <;> ring

theorem wave_cell (b : ℝ) (j : ℕ) (hj : j < 31) (r t : ℝ) :
    cell (wave b j r) t = wave b j r t * (1 - q (v j r)) := by
  have hv := (support j hj r).1.trans_le (support j hj r).2.1
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨hs,hc⟩ := cell_trig (v j r*t) (v j r*h/2) (by positivity)
  have eq (s : ℝ) : v j r*(t+s*(h/2)) = v j r*t+s*(v j r*h/2) := by ring
  unfold avg at hs hc
  unfold cell wave avg q
  by_cases hz : j=0
  · simp only [ite_eq_left hz,eq,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_div,intervalIntegral.integral_const_mul]
    rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)] at hs hc
    rw [hs,hc]
    ring
  · simp only [ite_eq_right hz,zero_add,eq,intervalIntegral.integral_const_mul]
    rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)] at hs
    rw [hs]
    ring

theorem packet_cell (b r t : ℝ) : cell (packet b r) t =
    ∑ j ∈ range 31, wave b j r t * (1 - q (v j r)) := by
  unfold cell avg packet
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · exact sum_congr rfl fun j hj => wave_cell b j (mem_range.mp hj) r t
  · intro j hj
    exact ((cont_wave b j (mem_range.mp hj)).comp (show Continuous
      (fun s : ℝ => (r,t+s*(h/2))) by fun_prop)).intervalIntegrable _ _

attribute [irreducible] packet
set_option maxHeartbeats 220000

theorem cont_comp {X : Type} [TopologicalSpace X] (b : ℝ) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun p => packet b (f p) (g p) := by
  have t := (cont_packet b).comp (hf.prodMk hg)
  exact t


theorem cell_input (b t : ℝ) :
    cell (input b) t = avg (fun r => cell (packet b r) t) / cap := by
  have he := avg_swap (f:=fun s r => packet b r (t+s*(h/2)))
    (cont_comp b continuous_snd (show Continuous (fun p : ℝ × ℝ => t+p.1*(h/2)) by fun_prop))
  unfold cell input
  rw [← he]
  unfold avg
  simp only [intervalIntegral.integral_div]
  ring

theorem avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg f - avg g = avg (fun r => f r - g r) := by
  unfold avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),sub_div]

theorem cont_packet_r (b t : ℝ) : Continuous fun r => packet b r t :=
  cont_comp b continuous_id continuous_const

theorem cont_packet_cell (b t : ℝ) : Continuous fun r => cell (packet b r) t := by
  have hc : Continuous (Function.uncurry (fun r s : ℝ => packet b r (t+s*(h/2)))) :=
    cont_comp b continuous_fst (show Continuous (fun p : ℝ × ℝ => t+p.2*(h/2)) by fun_prop)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun r s : ℝ => packet b r (t+s*(h/2))) hc (-1) 1).div_const 2

theorem residual_difference (t : ℝ) :
    residual 1 t - residual (-1) t =
    avg (fun r => 2*c*∑ j ∈ range 31, (-1:ℝ)^j * sin (v j r*t)) / cap := by
  unfold residual
  rw [cell_input, cell_input]
  unfold input
  rw [← sub_div, ← sub_div, ← sub_div, avg_sub (cont_packet_r _ _) (cont_packet_cell _ _),
    avg_sub (cont_packet_r _ _) (cont_packet_cell _ _),
    avg_sub (f:=fun r => packet 1 r t - cell (packet 1 r) t)
      (g:=fun r => packet (-1) r t - cell (packet (-1) r) t) ((cont_packet_r _ _).sub (cont_packet_cell _ _))
      ((cont_packet_r _ _).sub (cont_packet_cell _ _))]
  apply congrArg (· / cap)
  apply avg_congr
  intro r _
  rw [packet_cell,packet_cell]
  unfold packet
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hq := (q_pos ((support j (mem_range.mp hj) r).1.trans_le
    (support j (mem_range.mp hj) r).2.1) (support j (mem_range.mp hj) r).2.2).ne'
  unfold wave gain
  field_simp
  ring

def diff (t r : ℝ) := 2*c * ∑ j ∈ range 31, (-1:ℝ)^j * sin (v j r*t)

theorem diff_symm (t r : ℝ) :
    diff t r + diff t (-r) = 4*c*oddSum (u*t)*cos (d*cut r*t) := by
  have he : cut (-r) = -cut r := by unfold cut; grind
  unfold diff oddSum
  rw [← mul_add, ← sum_add_distrib, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  unfold v freq
  rw [he, add_mul _ (d*cut r) t, add_mul _ (d* -cut r) t, sin_add, sin_add, mul_neg, neg_mul, sin_neg, cos_neg]
  rw [show (2*(j:ℝ)+1)*(u*t) = (2*(j:ℝ)+1)*u*t by ring]
  ring

theorem diff_avg (t : ℝ) :
    avg (diff t) = avg (fun r => 2*c*oddSum (u*t)*cos (d*cut r*t)) := by
  have hc : Continuous (diff t) := by
    unfold diff
    refine Continuous.mul (continuous_const (y:=2*c)) ?_
    refine continuous_finsetSum (f:=fun j r => (-1:ℝ)^j * sin (v j r*t)) (range 31) ?_
    intro j _
    have := cont_v j
    fun_prop
  have hn : Continuous fun r => diff t (-r) := hc.comp continuous_neg
  have ea : (∫ r in (-1:ℝ)..1, diff t (-r)) = (∫ r in (-1:ℝ)..1, diff t r) := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  calc
    _ = avg (fun r => (diff t r + diff t (-r))/2) := by
      unfold avg
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add
        (hc.intervalIntegrable _ _) (hn.intervalIntegrable _ _), ea]
      ring
    _ = _ := by apply avg_congr; intro r _; rw [diff_symm]; ring

theorem identical (m : ℤ) (hm : |m| ≤ 30) :
    residual 1 (m*T) = residual (-1) (m*T) := by
  apply sub_eq_zero.mp
  rw [residual_difference]
  change avg (diff _) / cap = _
  rw [diff_avg,finite_null m hm]
  simp [avg]

theorem extra : residual 1 (31*T) ≠ residual (-1) (31*T) := by
  apply sub_ne_zero.mp
  rw [residual_difference]
  change avg (diff _) / cap ≠ _
  rw [diff_avg,extra_mode]
  have hp : 0 < c := q_pos sampling.2.2.1 (by unfold lo hi d u; norm_num)
  have hc : Continuous fun r => 2*c*31*cos (d*cut r*(31*T)) := by unfold cut; fun_prop
  have hb (r : ℝ) : 1/2 ≤ cos (d*cut r*(31*T)) := by
    have ht : |d*cut r*(31*T)| ≤ 1/2 := by
      rw [abs_mul,abs_mul,abs_of_pos (show 0 < d by unfold d u; norm_num),
        abs_of_pos (show 0 < 31*T by unfold T; positivity)]
      have hh := mul_le_mul_of_nonneg_right (cut_bound r) (show 0 ≤ π by positivity)
      unfold d u T
      linarith [pi_lt_d2]
    have hy := cos_bound (ht.trans (by norm_num))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) ht 4
    rw [sq_abs] at h2
    linarith [(abs_le.mp hy).1]
  have hl := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-1:ℝ) ≤ 1)
    ((continuous_const (y:=2*c*31*(1/2))).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun r _ => mul_le_mul_of_nonneg_left (hb r) (by positivity))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl
  unfold avg
  exact (div_pos (div_pos (by linarith) (by norm_num)) cap_pos).ne'

/-- The input envelope does not assume the sample peak is the continuous peak. -/
theorem tail_wave (b : ℝ) (hb : |b| = 1) (r t : ℝ) :
    |∑ j ∈ range 30, wave b (j+1) r t| ≤ 0.235 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) tail)
  intro j hj
  have he := gain_est (j+1) (by have := mem_range.mp hj; omega) r
  simp only [wave, Nat.succ_ne_zero, ite_false, zero_add, abs_mul, hb, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_pos he.1]
  exact le_trans (mul_le_of_le_one_right he.1.le (abs_sin_le_one _)) he.2

theorem head_gain (r : ℝ) : gain 0 r ≤ 1.002 := by
  have hh := (gain_est 0 (by decide) r).2
  norm_num [bound] at hh
  linarith

theorem envelope (b : ℝ) (hb : |b| = 1) (t : ℝ) :
    |input b t| ≤ 1.37 / cap := by
  unfold input
  rw [abs_div, abs_of_pos cap_pos]
  apply div_le_div_of_nonneg_right _ cap_pos.le
  apply avg_bound (cont_packet_r _ _)
  intro r
  unfold packet
  rw [sum_range_succ']
  refine (abs_add_le _ _).trans ?_
  have ht := tail_wave b hb r t
  have hg := lead r
  have hh : |wave b 0 r t| ≤ 1.002*(1/8+1) := by
    simp only [wave,ite_true,pow_zero,mul_one,abs_mul,abs_of_pos (show 0 < gain 0 r by linarith)]
    refine mul_le_mul (head_gain r) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
    rw [abs_div,abs_mul,hb,one_mul,abs_of_pos (show (0:ℝ) < 8 by norm_num)]
    exact add_le_add (div_le_div_of_nonneg_right (abs_cos_le_one _) (by norm_num)) (abs_sin_le_one _)
  linarith

theorem head_diff (r t : ℝ) (ht : |t| ≤ 30*T) :
    |(wave 1 0 r t - wave (-1) 0 r t) - 2*sin (u*t)| ≤ 0.014 := by
  have hq : |gain 0 r - 1| ≤ 0.005 := abs_le.mpr
    ⟨by linarith [lead r],by linarith [head_gain r]⟩
  have he : |v 0 r*t-u*t| ≤ 0.002 := by
    rw [show v 0 r*t-u*t = d*cut r*t by unfold v freq; push_cast; ring,
      abs_mul,abs_mul,abs_of_pos (show 0 < d by unfold d u; norm_num)]
    have hh := mul_le_mul_of_nonneg_right (cut_bound r) (abs_nonneg t)
    unfold d u
    unfold T at ht
    linarith [pi_lt_d2]
  have hp : |(gain 0 r-1) * sin (v 0 r*t)| ≤ 0.005 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hq
  have hs := (abs_sin_sub_sin_le (v 0 r*t) (u*t)).trans he
  simp only [wave, ite_true, pow_zero, mul_one]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp).1,(abs_le.mp hs).1],
    by linarith [(abs_le.mp hp).2,(abs_le.mp hs).2]⟩

theorem separation (t : ℝ) (ht : |t| ≤ 30*T) (hu : 0.7 ≤ |sin (u*t)|) :
    0.91 ≤ |cap*(input 1 t - input (-1) t)| := by
  have hb : |avg (fun r => packet 1 r t - packet (-1) r t - 2*sin (u*t))| ≤ 0.484 := by
    refine avg_bound (f:=fun r => packet 1 r t - packet (-1) r t - 2*sin (u*t)) (((cont_packet_r _ _).sub (cont_packet_r _ _)).sub continuous_const) ?_
    intro r
    unfold packet
    rw [sum_range_succ' _ 30, sum_range_succ' _ 30]
    have h1 := abs_le.mp (tail_wave 1 (by norm_num) r t)
    have h2 := abs_le.mp (tail_wave (-1) (by norm_num) r t)
    have h3 := abs_le.mp (head_diff r t ht)
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2,h3.1], by linarith [h1.2,h2.1,h3.2]⟩
  have he : avg (fun _ => 2*sin (u*t)) = 2*sin (u*t) := by
    unfold avg; rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have he' := avg_sub (f:=fun r => packet 1 r t - packet (-1) r t) ((cont_packet_r 1 t).sub (cont_packet_r (-1) t))
    (continuous_const (y:=2*sin (u*t)))
  rw [he,← avg_sub (cont_packet_r _ _) (cont_packet_r _ _)] at he'
  rw [← he'] at hb
  unfold input
  rw [← sub_div,mul_div_cancel₀ _ cap_pos.ne']
  have hn := abs_sub_le (2*sin (u*t)) (avg (fun r => packet 1 r t) - avg (fun r => packet (-1) r t)) 0
  rw [sub_zero,sub_zero,abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_sub_comm (2*sin (u*t))] at hn
  linarith

/-- The factor in the theorem is evaluated using the lower band edge. -/
def factor : ℝ := h*hi / (1024 * √(c*(2-c)))

theorem factor_bounds : 0 < factor ∧ factor < 0.21 := by
  let x := lo*h/2
  have hh : 0 < h := by unfold h; positivity
  have hl := sampling.2.2.1
  have hx : 0 < x := by unfold x; positivity
  have hp : 0 < hi := by unfold hi d u; norm_num
  have hc : 999/1000*x^2/6 ≤ c ∧ c ≤ x^2/6 :=
    q_est hl (by unfold lo hi d u; norm_num)
  have ht : x ≤ 0.1 := by unfold x lo d u h; linarith [pi_lt_d2]
  have he : 0.57*x < √(c*(2-c)) := by
    apply Real.lt_sqrt_of_sq_lt
    have he1 : c ≤ 1/600 := by nlinarith [hc.2]
    nlinarith [hc.1,mul_nonneg (show 0 ≤ c by nlinarith [hc.1]) (sub_nonneg.mpr he1)]
  have hs : 0 < √(c*(2-c)) := by linarith
  unfold factor
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).2 ?_⟩
  unfold x lo d u at he
  unfold hi d u
  linarith

theorem region (t : ℝ) (h1 : 16*T ≤ |t|) (h2 : |t| ≤ 30*T) : 0.7 ≤ |sin (u*t)| := by
  have hp : π/4 ≤ u*|t| := by unfold u; unfold T at h1; linarith [pi_pos]
  have hm : u*|t| ≤ π/2 := by unfold u; unfold T at h2; linarith [pi_pos]
  have hr := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ π/4) hm hp
  rw [sin_pi_div_four] at hr
  have : (1.4:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have he : |sin (u*t)| = |sin (u*|t|)| := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,mul_neg,sin_neg,abs_neg]
  rw [he]
  exact le_trans (by linarith : 0.7 ≤ sin (u*|t|)) (le_abs_self _)

def loss (z : ℝ) (b t : ℝ) := (cap*(z-input b t))^2

theorem joint (z t : ℝ) (hl : 16*T ≤ |t|) (ht : |t| ≤ 30*T) :
    0.41 ≤ loss z 1 t + loss z (-1) t := by
  have he := separation t ht (region t hl ht)
  have hs := pow_le_pow_left₀ (by norm_num) he 2
  rw [sq_abs] at hs
  unfold loss
  linarith [sq_nonneg (cap*(2*z-input 1 t-input (-1) t))]

def window := Finset.Icc (-30 : ℤ) 30
def sampleLoss (z : ℤ → ℝ) (b : ℝ) :=
  ∑ m ∈ window, (z m - input b (m*T))^2
def budget : ℝ := 61 * (factor * (1.37 / cap))^2

theorem scale_budget : cap^2 * budget < 5.1 := by
  have he := factor_bounds
  have hc := cap_pos
  unfold budget
  rw [show cap^2 * (61 * (factor * (1.37 / cap))^2) = 61*(factor*1.37)^2 by field_simp]
  nlinarith [he.1,he.2]

theorem sample_obstruction (z : ℤ → ℝ) :
    ¬ (sampleLoss z 1 ≤ budget ∧ sampleLoss z (-1) ≤ budget) := by
  rintro ⟨ha,hb⟩
  let s := window.filter fun m => 16 ≤ |m|
  have hs : s.card = 30 := by decide
  let g := fun m : ℤ => loss (z m) 1 (m*T) + loss (z m) (-1) (m*T)
  have hp : 0 < T := by unfold T; positivity
  have hh : (∑ _m ∈ s, (0.41:ℝ)) ≤ ∑ m ∈ window, g m := by
    refine le_trans (b := ∑ m ∈ s, g m) (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (by intros; unfold g loss; positivity))
    intro m hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    have h3 : |m| ≤ 30 := abs_le.mpr (mem_Icc.mp h1)
    apply joint
    · rw [abs_mul,abs_of_pos hp, ← Int.cast_abs]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hp.le
    · rw [abs_mul,abs_of_pos hp, ← Int.cast_abs]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hp.le
  rw [sum_const,hs,nsmul_eq_mul] at hh
  unfold g loss at hh
  simp only [mul_pow, sum_add_distrib, ← mul_sum] at hh
  unfold sampleLoss at ha hb
  have he := sq_nonneg cap
  linarith [mul_le_mul_of_nonneg_left ha he,mul_le_mul_of_nonneg_left hb he,scale_budget]

def obs (b : ℝ) (m : {m : ℤ // |m| ≤ 30}) := residual b (m.val*T)
theorem collision : obs 1 = obs (-1) := funext fun m => identical _ m.property

theorem no_sample_decoder {Code : Type} (quant : ({m : ℤ // |m| ≤ 30} → ℝ) → Code)
    (decode : Code → ℤ → ℝ) :
    ¬ (sampleLoss (decode (quant (obs 1))) 1 ≤ budget ∧
       sampleLoss (decode (quant (obs (-1)))) (-1) ≤ budget) := by
  rw [collision]
  exact sample_obstruction _

def err (z : ℝ → ℝ) (b t : ℝ) := (z t - input b t)^2
def fits (z : ℝ → ℝ) (b : ℝ) := Integrable (err z b) ∧ (∫ t, err z b t) ≤ budget

theorem continuous_obstruction (z : ℝ → ℝ) : ¬ (fits z 1 ∧ fits z (-1)) := by
  rintro ⟨⟨ia,ha⟩,⟨ib,hb⟩⟩
  let g := fun t => cap^2 * (err z 1 t + err z (-1) t)
  have ig : Integrable g := (ia.add ib).const_mul _
  have nn : ∀ t, 0 ≤ g t := by intro t; unfold g err; positivity
  have ht : 2 < T := by unfold T; linarith [Real.pi_gt_three]
  have hlow : (∫ _t in Set.Icc (16*T) (30*T), (0.41:ℝ)) ≤ ∫ t in Set.Icc (16*T) (30*T), g t := by
    refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) ig.integrableOn measurableSet_Icc ?_
    intro t hmem
    have ht0 : 0 ≤ t := le_trans (by linarith : 0 ≤ 16*T) hmem.1
    have hh := joint (z t) t (by rw [abs_of_nonneg ht0]; exact hmem.1)
      (by rw [abs_of_nonneg ht0]; exact hmem.2)
    simp only [loss,mul_pow,← mul_add] at hh
    exact hh
  have he := hlow.trans (setIntegral_le_integral ig (Filter.Eventually.of_forall nn))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith)] at he
  unfold g at he
  rw [integral_const_mul,integral_add ia ib] at he
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg cap),
    mul_le_mul_of_nonneg_left hb (sq_nonneg cap),scale_budget]

theorem no_continuous_decoder {Code : Type} (quant : ({m : ℤ // |m| ≤ 30} → ℝ) → Code)
    (decode : Code → ℝ → ℝ) :
    ¬ (fits (decode (quant (obs 1))) 1 ∧ fits (decode (quant (obs (-1)))) (-1)) := by
  rw [collision]
  exact continuous_obstruction _

/-- On this band the edge value really minimizes the squared denominator. -/
theorem q_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ hi) : q a ≤ q b := by
  have hp := ha.trans_le hab
  have hh : 0 < h := by unfold h; positivity
  let x := a*h/2
  let y := b*h/2
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : x ≤ y := by unfold x y; gcongr
  have he : y ≤ π := by
    have hl : b ≤ 3/2 := hb.trans sampling.2.2.2.le
    unfold y h
    linarith [mul_le_mul_of_nonneg_right hl pi_pos.le,pi_pos]
  have hk : avg (fun s => cos (0+s*y)) ≤ avg (fun s => cos (0+s*x)) := by
    unfold avg
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro s hs
    have hs1 := abs_le.mpr hs
    rw [zero_add,zero_add,← cos_abs (s*y),← cos_abs (s*x),abs_mul,abs_mul,abs_of_pos hx,abs_of_pos hy]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
      ((mul_le_of_le_one_left hy.le hs1).trans he) (mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
  rw [(cell_trig 0 y hy).2,(cell_trig 0 x hx).2,cos_zero,one_mul,one_mul] at hk
  exact sub_le_sub_left hk _

theorem denominator_min {w : ℝ} (hw : lo ≤ w) (he : w ≤ hi) :
    c*(2-c) ≤ q w*(2-q w) := by
  have hl := sampling.2.2.1
  have hq : c ≤ q w := q_mono hl hw he
  have hh : 0 < h := by unfold h; positivity
  have hm := hl.trans_le hw
  have ht : w*h/2 ≤ 1 := by
    have hw' := he.trans sampling.2.2.2.le
    unfold h
    nlinarith [pi_lt_d2,pi_pos]
  have hu : q w ≤ 1 := by
    have := (q_est hm he).2
    nlinarith [show 0 < w*h/2 by positivity]
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 2-c-q w by linarith)]

theorem reversal (t : ℝ) : input 1 (-t) = input (-1) t := by
  unfold input
  apply congrArg (· / cap)
  apply avg_congr
  intro r _
  unfold packet
  refine sum_congr rfl fun j _ => ?_
  simp only [wave,mul_neg,cos_neg,sin_neg]
  ring

set_option maxHeartbeats 680000 in
theorem normalized (b : ℝ) (hb : |b| = 1) (t : ℝ) : |input b t| ≤ 1 := by
  unfold input
  rw [abs_div,abs_of_pos cap_pos,div_le_iff₀ cap_pos,one_mul]
  apply avg_bound (cont_packet_r _ _)
  intro r
  have hg (j : ℕ) (hj : j < 31) : gain j r ≤ gain j (-1) := by
    have hs := support j hj (-1)
    have hp := hs.1.trans_le hs.2.1
    have hm : v j (-1) ≤ v j r := by
      have hl := (abs_le.mp (cut_bound r)).1
      unfold v
      rw [show cut (-1) = -1 by norm_num [cut]]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hl (by unfold d u; norm_num)) _
    have hc : 0 ≤ c := (q_pos sampling.2.2.1 (by unfold lo hi d u; norm_num)).le
    have he : q (v j (-1)) ≤ q (v j r) := q_mono hp hm (support j hj r).2.2
    unfold gain
    exact div_le_div_of_nonneg_left hc (q_pos hp hs.2.2) he
  have hc : gain 0 (-1) = 1 := by
    have he : v 0 (-1) = lo := by norm_num [v,freq,cut,lo]; ring
    have hn := q_pos sampling.2.2.1 (by unfold lo hi d u; norm_num)
    unfold gain c
    rw [he,div_self hn.ne']
  unfold packet cap
  rw [sum_range_succ' _ 30, sum_range_succ' _ 30,hc]
  refine (abs_add_le _ _).trans ?_
  have he : |∑ j ∈ range 30, wave b (j+1) r t| ≤ ∑ j ∈ range 30, gain (j+1) (-1) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j hj
    have hn : j+1 < 31 := by have := mem_range.mp hj; omega
    have hp := (gain_est (j+1) hn r).1
    simp only [wave, Nat.succ_ne_zero, ite_false, zero_add, abs_mul, hb, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos hp]
    exact (mul_le_of_le_one_right hp.le (abs_sin_le_one _)).trans (hg _ hn)
  have hd : |wave b 0 r t| ≤ 1/8+1 := by
    have hp := (gain_est 0 (by decide) r).1
    simp only [wave,ite_true,pow_zero,mul_one,abs_mul,abs_of_pos hp]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((hg 0 (by decide)).trans hc.le)).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,hb,one_mul,abs_of_pos (show (0:ℝ) < 8 by norm_num)]
    exact add_le_add (div_le_div_of_nonneg_right (abs_cos_le_one _) (by norm_num)) (abs_sin_le_one _)
  linarith

end ErrorSensing
end

#print axioms ErrorSensing.sampling
#print axioms ErrorSensing.support
#print axioms ErrorSensing.denominator_min
#print axioms ErrorSensing.normalized
#print axioms ErrorSensing.reversal
#print axioms ErrorSensing.envelope
#print axioms ErrorSensing.factor_bounds
#print axioms ErrorSensing.identical
#print axioms ErrorSensing.extra
#print axioms ErrorSensing.no_sample_decoder
#print axioms ErrorSensing.no_continuous_decoder

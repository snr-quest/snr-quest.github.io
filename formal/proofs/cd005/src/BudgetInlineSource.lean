import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace CD005BudgetInline

/-- The strict-bit argument is uniform in the candidate. -/
theorem budget_all_inline : ∀ t : Candidate, valid t → Budget t := by
  have bp {s w:ℝ} (hs:s<1/8) (hw:w ∈ band s):0<w:=by
   have h:=mul_pos (sub_pos.mpr hs) pi_pos;linarith[hw.1]
  have qc {s:ℝ} (hs:s<1/8):ContinuousOn q (band s):=by
   unfold q;have h1:ContinuousOn (fun w:ℝ => w/32) (band s):=continuousOn_id.div_const _
   have h2:=continuous_sin.comp_continuousOn' h1
   exact continuousOn_const.sub (h2.div h1 fun w hw => (div_pos (bp hs hw) (by norm_num:(0:ℝ)<32)).ne')
  have qp {s w:ℝ} (hs:s<1/8) (hw:w ∈ band s):0<q w:=by
   have hx:0<w/32:=div_pos (bp hs hw) (by norm_num);rw[q,sub_pos,div_lt_one hx]
   exact sin_lt hx
  have bl {s:ℝ} (hs:0<s):(1/8-s)*π<(1/8+s)*π:=by
   nlinarith[pi_pos]
  have vb {s:ℝ} (hs:0<s):volume.real (band s)=2*s*π:=by
   rw[band,volume_real_Icc_of_le (bl hs).le];ring
  have sp {f:ℝ→ℝ} {a b:ℝ}
    (hab:a<b) (hf:ContinuousOn f (Set.Icc a b)) (hpos:∀x ∈ Set.Icc a b,0<f x):
    0<∫x in Set.Icc a b,f x:=by
   have hnn:0≤ᵐ[volume.restrict (Set.Icc a b)] f:= (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => (hpos x hx).le)
   refine(setIntegral_pos_iff_support_of_nonneg_ae hnn hf.integrableOn_Icc).2 ?_
   rw[Set.inter_eq_right.mpr (fun x hx => (hpos x hx).ne'),volume_Icc]
   exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  have qq {s:ℝ} (hs0:0<s) (hs:s<1/8): 0<∫w in band s,q w^2:=by
   apply sp (bl hs0) ((qc hs).pow 2);intro w hw
   exact pow_pos (qp hs hw) 2
  have gp {s:ℝ} (hs0:0<s) (hs:s<1/8):0<gainNorm s:=by
   rw[gainNorm]
   exact sqrt_pos.2 (div_pos (qq hs0 hs) pi_pos)
  have az (s:ℝ):admissible s (fun _:ℝ => (0:ℂ)):=by
   refine⟨integrable_zero (α:=ℝ) (ε':=ℂ) (μ:=volume.restrict (band s)),by simp,by simp⟩
  have an {s:ℝ} {F:ℝ→ℂ} (hF:admissible s F):admissible s (-F):=by
   refine⟨hF.1.neg,?_,?_⟩
   ·simpa only[Pi.neg_apply,norm_neg] using hF.2.1
   ·simpa only[Pi.neg_apply,norm_neg] using hF.2.2
  have ac (s:ℝ) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    {F G:ℝ→ℂ} (hF:admissible s F) (hG:admissible s G):
    admissible s (a•F+b•G):=by
   have hi:IntegrableOn (fun w => a•F w+b•G w) (band s):=(hF.1.smul a).add (hG.1.smul b);have hm:IntegrableOn (fun w => a*‖F w‖^2+b*‖G w‖^2) (band s):= (hF.2.1.const_mul a).add (hG.2.1.const_mul b)
   have hp:∀w,‖(a•F+b•G) w‖^2≤a*‖F w‖^2+b*‖G w‖^2:=by
    intro w;have h1:‖(a•F+b•G) w‖≤a*‖F w‖+b*‖G w‖:=by
     simpa[norm_smul,norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using norm_add_le (a•F w) (b•G w)
    have h2:(a*‖F w‖+b*‖G w‖)^2≤a*‖F w‖^2+b*‖G w‖^2:=by
     have h:a*‖F w‖^2+b*‖G w‖^2-(a*‖F w‖+b*‖G w‖)^2= a*b*(‖F w‖-‖G w‖)^2:=by rw[show a=1-b by linarith];ring
     nlinarith[mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖F w‖-‖G w‖))]
    exact(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h1 |>.trans h2
   have h2i:IntegrableOn (fun w => ‖(a•F+b•G) w‖^2) (band s):=by
    refine Integrable.mono' hm (hi.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards with w
    rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hp w
   refine⟨hi,h2i,?_⟩
   rw[div_le_one pi_pos]
   calc (∫w in band s,‖(a•F+b•G) w‖^2)≤∫w in band s,a*‖F w‖^2+b*‖G w‖^2:= integral_mono h2i hm hp
    _=a*(∫w in band s,‖F w‖^2)+b*(∫w in band s,‖G w‖^2):=by
      rw[integral_add (hF.2.1.const_mul a) (hG.2.1.const_mul b),integral_const_mul,integral_const_mul]
    _≤a*π+b*π:=add_le_add
      (mul_le_mul_of_nonneg_left ((div_le_one pi_pos).mp hF.2.2) ha)
      (mul_le_mul_of_nonneg_left ((div_le_one pi_pos).mp hG.2.2) hb)
    _=π:=by rw[← add_mul,hab,one_mul]
  have cc (s:ℝ) (a b:ℝ) {F G:ℝ→ℂ}
    (hF:admissible s F) (hG:admissible s G):
    center s (a•F+b•G)=a*center s F+b*center s G:=by
   have hFre:IntegrableOn (fun w:ℝ => (F w).re) (band s):=hF.1.re;have hGre:IntegrableOn (fun w:ℝ => (G w).re) (band s):=hG.1.re
   unfold center;have hpt:(fun w:ℝ => ((a•F+b•G) w).re)= fun w => a*(F w).re+b*(G w).re:=by
    funext w
    simp only[Pi.add_apply,Pi.smul_apply,RCLike.real_smul_eq_coe_mul,Complex.add_re];rw[Complex.mul_re,Complex.mul_re];simp
   rw[hpt,integral_add (hFre.const_mul a) (hGre.const_mul b)];simp only[integral_const_mul]
   ring
  have cn {s:ℝ} {F:ℝ→ℂ} (hF:admissible s F):center s (-F)=-center s F:=by
   simpa using cc s (-1) 0 hF (az s)
  have ri {s:ℝ} (hs:s<1/8) {F:ℝ→ℂ}
    (hF:admissible s F) (j:ℤ):
    IntegrableOn (fun w => q w* (F w*Complex.exp ((((j:ℝ)*w:ℝ):ℂ)*Complex.I)).re) (band s):=by
   let E:ℝ→ℂ:=fun w => Complex.exp ((((j:ℝ)*w:ℝ):ℂ)*Complex.I);have hE:ContinuousOn E (band s):=by fun_prop
   have hFE:IntegrableOn (fun w => F w*E w) (band s):= hF.1.mul_bdd (c:=1) (hE.aestronglyMeasurable measurableSet_Icc)
     (Eventually.of_forall fun w => by dsimp[E];rw[Complex.norm_exp_ofReal_mul_I])
   have hq:AEStronglyMeasurable q (volume.restrict (band s)):= (qc hs).aestronglyMeasurable measurableSet_Icc;have hqb:∀ᵐ w ∂(volume.restrict (band s)),‖q w‖≤1:=by
    filter_upwards[ae_restrict_mem measurableSet_Icc] with w hw
    rw[norm_eq_abs,abs_of_nonneg (qp hs hw).le];have hx:0<w/32:=div_pos (bp hs hw) (by norm_num)
    have hlt:w/32<π:=by
     have h1:w<π/4:=by
      have h:=mul_lt_mul_of_pos_right (show 1/8+s<1/4 by linarith) pi_pos;linarith[hw.2]
     nlinarith[bp hs hw,pi_pos]
    have hsp:=sin_pos_of_pos_of_lt_pi hx hlt;unfold q
    have hdiv:0≤sin (w/32)/(w/32):=(div_pos hsp hx).le;linarith
   simpa only[E,RCLike.re_eq_complex_re,IntegrableOn] using hFE.re.bdd_mul (c:=1) hq hqb
  have m2 {α:Type}[MeasurableSpace α] {μ:Measure α}
    {E:Type}[NormedAddCommGroup E] {f:α→E} (hf:AEStronglyMeasurable f μ)
    (h:Integrable (fun x => ‖f x‖^2) μ):MemLp f 2 μ:=by
   rw[← integrable_norm_rpow_iff hf (by norm_num) (by norm_num)];norm_num
   exact h
  have am (s:ℝ) (F:ℝ→ℂ) (hF:admissible s F): MemLp F 2 (volume.restrict (band s)):= m2 hF.1.1 hF.2.1
  have pq {s:ℝ} (hs:0<s) (hs':s<1/8): (∫w in band s,(q w/gainNorm s)^2)=π:=by
   have hG:gainNorm s≠0:=(gp hs hs').ne';have hI:(∫w in band s,q w^2)≠0:=(qq hs hs').ne'
   calc
    (∫w in band s,(q w/gainNorm s)^2)= (∫w in band s,q w^2)/(gainNorm s)^2:=by
     rw[← integral_div]
     apply integral_congr_ae;filter_upwards with w
     ring
    _=π:=by rw[gainNorm,sq_sqrt (div_pos (qq hs hs') pi_pos).le];field_simp[hI,pi_ne_zero]
  have cs {s:ℝ} {F g:ℝ→ℂ} (hF:admissible s F)
    (hg:MemLp g 2 (volume.restrict (band s))):
    |(∫w in band s,(F w*g w).re)/π| ≤ sqrt ((∫w in band s,‖g w‖^2)/π):=by
   let B:ℝ:=∫w in band s,‖g w‖^2;have hFm:=am s F hF
   have hcs:=integral_mul_norm_le_Lp_mul_Lq
    (μ:=volume.restrict (band s)) (f:=F) (g:=g) (p:=(2:ℝ)) (q:=(2:ℝ))
    HolderConjugate.two_two (by simpa using hFm) (by simpa using hg)
   norm_num[sqrt_eq_rpow] at hcs
   have hprod:=hFm.integrable_mul hg;have hle:(∫w in band s, |(F w*g w).re|)≤∫w in band s,‖F w‖*‖g w‖:=by
    apply integral_mono
    ·simpa only[Pi.mul_apply,RCLike.re_eq_complex_re] using hprod.re.abs
    ·simpa only[Pi.mul_apply,norm_mul] using hprod.norm
    ·intro w;simpa only[norm_mul] using Complex.abs_re_le_norm (F w*g w)
   have hbound: |(∫w in band s,(F w*g w).re)| ≤sqrt π*sqrt B:=by
    have hpi:sqrt (∫w in band s,‖F w‖^2)≤sqrt π:= sqrt_le_sqrt ((div_le_one pi_pos).mp hF.2.2)
    calc |(∫w in band s,(F w*g w).re)| ≤∫w in band s, |(F w*g w).re| := abs_integral_le_integral_abs
     _≤∫w in band s,‖F w‖*‖g w‖:=hle
     _≤sqrt (∫w in band s,‖F w‖^2)*sqrt B:=by
       have h:=hcs;norm_num[sqrt_eq_rpow,B] at h ⊢
       exact h
     _≤sqrt π*sqrt B:=by gcongr
   have hB:0≤B:=integral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _);rw[abs_div,abs_of_pos pi_pos]
   calc |(∫w in band s,(F w*g w).re)| /π≤(sqrt π*sqrt B)/π:=by gcongr
    _=sqrt B/sqrt π:=by
     rw[div_eq_div_iff pi_pos.ne' (sqrt_pos.2 pi_pos).ne']
     calc (sqrt π*sqrt B)*sqrt π=sqrt B*(sqrt π*sqrt π):=by ring
      _=sqrt B*π:=by rw[mul_self_sqrt pi_pos.le]
    _=sqrt (B/π):=by rw[sqrt_div hB]
  have ab {s:ℝ} (hs:0<s) {F:ℝ→ℂ} (hF:admissible s F): |center s F| ≤sqrt (2*s):=by
   have hmem:Integrable (fun w:ℝ => ‖((1:ℂ))‖^2) (volume.restrict (band s)):=by
    have h:ContinuousOn (fun w:ℝ => ‖((1:ℂ))‖^2) (band s):=by fun_prop
    exact h.integrableOn_Icc
   have hg:MemLp (fun _:ℝ => (1:ℂ)) 2 (volume.restrict (band s)):= m2 ((continuousOn_const:ContinuousOn (fun _:ℝ => (1:ℂ)) (band s)).aestronglyMeasurable measurableSet_Icc) hmem;have h:=cs hF hg
   have hvol:(∫_w in band s,‖(1:ℂ)‖^2)=2*s*π:=by simp[vb hs]
   simp only[mul_one,hvol] at h;have hc:2*s*π/π=2*s:=by field_simp
   rwa[hc] at h
  have bs (B:ℕ) (hB:1≤B) {r r':ℝ}
    (hr1:-1≤r) (hr2:r≤1) (hr1':-1≤r') (hr2':r'≤1)
    (h:binIndex B r=binIndex B r'):
    |r-r'| ≤2/((2^B-1:ℕ):ℝ):=by
   set L:ℕ:=2^B-1
   have h2:1<2^B:=by simpa using pow_lt_pow_right₀ (by norm_num:(1:ℕ)<2) hB
   have hLpos:0<L:=by dsimp[L];omega
   have hLr:(0:ℝ)<(L:ℝ):=by exact_mod_cast hLpos
   set y:ℝ:=(r+1)*(L:ℝ)/2
   set y':ℝ:=(r'+1)*(L:ℝ)/2
   have hy0:0≤y:=div_nonneg (mul_nonneg (by linarith) hLr.le) (by norm_num);have hyL:y≤(L:ℝ):=by
    dsimp[y];rw[div_le_iff₀ (by norm_num:(0:ℝ)<2)];nlinarith
   have hy'0:0≤y':=div_nonneg (mul_nonneg (by linarith) hLr.le) (by norm_num);have hy'L:y'≤(L:ℝ):=by
    dsimp[y'];rw[div_le_iff₀ (by norm_num:(0:ℝ)<2)];nlinarith
   set k:ℕ:=min (L-1) ⌊y⌋₊
   have hk:min (L-1) ⌊y'⌋₊=k:=by
    dsimp[k,y,y'];simpa[binIndex,L] using h.symm
   have key:∀z:ℝ,0≤z→z≤(L:ℝ)→min (L-1) ⌊z⌋₊=k→ (k:ℝ)≤z∧z≤(k:ℝ)+1:=by
    intro z hz0 hzL hm;have hfz:(⌊z⌋₊:ℝ)≤z:=Nat.floor_le hz0
    have hzf:z<(⌊z⌋₊:ℝ)+1:=Nat.lt_floor_add_one z;have hkf:k≤⌊z⌋₊:=by rw[← hm];exact Nat.min_le_right _ _
    have hkR:(k:ℝ)≤(⌊z⌋₊:ℝ):=by exact_mod_cast hkf
    refine⟨hkR.trans hfz,?_⟩
    by_cases hc:⌊z⌋₊≤L-1
    ·have hkeq:k=⌊z⌋₊:=by rw[← hm];exact Nat.min_eq_right hc
     have hkc:(k:ℝ)=(⌊z⌋₊:ℝ):=by exact_mod_cast hkeq
     linarith
    ·have hfl:⌊z⌋₊=L:=by
      have hfL:⌊z⌋₊≤L:=Nat.floor_le_of_le (by simpa using hzL);omega
     have hkeq:k=L-1:=by rw[← hm,hfl];exact Nat.min_eq_left (Nat.sub_le _ _)
     have hkc:(k:ℝ)=(L:ℝ)-1:=by
      have h:=congrArg (fun n:ℕ => (n:ℝ)) hkeq;rw[Nat.cast_sub (by omega:1≤L)] at h;norm_num at h;exact h
     linarith
   have hk1:=key y hy0 hyL rfl;have hk2:=key y' hy'0 hy'L hk
   have hyy: |y-y'| ≤1:=by
    rw[abs_le];constructor<;>linarith[hk1.1,hk1.2,hk2.1,hk2.2]
   have hdiff:r-r'=2*(y-y')/(L:ℝ):=by
    dsimp[y,y'];field_simp[hLr.ne'];ring
   rw[hdiff,abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),abs_of_pos hLr]
   calc 2* |y-y'| /(L:ℝ)≤2*1/(L:ℝ):=by gcongr
    _=2/(L:ℝ):=by ring
    _=2/((2^B-1:ℕ):ℝ):=rfl
  have bc (B:ℕ) (hB:1≤B) {r:ℝ}
    (hr: |r| <1/((2^B-1:ℕ):ℝ)):binIndex B r=2^(B-1)-1:=by
   set L:ℕ:=2^B-1
   set k0:ℕ:=2^(B-1)-1
   have hpow:2^B=2*2^(B-1):=by
    have h:=pow_succ 2 (B-1);rw[show (B-1)+1=B by omega] at h;rw[h];ring
   have hp:0<2^(B-1):=pow_pos (by norm_num) _;have hLpos:0<L:=by dsimp[L];omega
   have hLr:(0:ℝ)<(L:ℝ):=by exact_mod_cast hLpos
   have hLeq:L=2*k0+1:=by dsimp[L,k0];omega
   have hk0R:(k0:ℝ)=((L:ℝ)-1)/2:=by
    have h:=congrArg (fun n:ℕ => (n:ℝ)) hLeq;push_cast at h;linarith
   have hrL: |r*(L:ℝ)| <1:=by
    rw[abs_mul,abs_of_pos hLr];have h:=mul_lt_mul_of_pos_right hr hLr
    field_simp[hLr.ne'] at h;exact h
   set y:ℝ:=(r+1)*(L:ℝ)/2
   have hysub:y-(k0:ℝ)=(r*(L:ℝ)+1)/2:=by
    dsimp[y];rw[hk0R];ring
   have hy0:0≤y:=by
    have hk0:(0:ℝ)≤k0:=Nat.cast_nonneg _;have h:=(abs_lt.mp hrL).1
    have:0<y-(k0:ℝ):=by rw[hysub];linarith
    linarith
   have hygt:(k0:ℝ)<y:=by
    rw[← sub_pos,hysub];have:=(abs_lt.mp hrL).1;linarith
   have hylt:y<(k0:ℝ)+1:=by
    have h:=(abs_lt.mp hrL).2;have:y-(k0:ℝ)<1:=by rw[hysub];linarith
    linarith
   have hf:⌊y⌋₊=k0:=by
    rw[Nat.floor_eq_iff hy0];exact⟨le_of_lt hygt,by simpa using hylt⟩
   simp only[binIndex];change min (L-1) ⌊y⌋₊=k0;rw[hf];exact Nat.min_eq_right (by omega)
  have mc {s:ℝ} {g:ℝ→ℂ} (hg:ContinuousOn g (band s)): MemLp g 2 (volume.restrict (band s)):= m2 (hg.aestronglyMeasurable measurableSet_Icc)
    (hg.norm.pow 2).integrableOn_Icc
  have dp {B:ℕ} (hB:1≤B):(0:ℝ)<((2^B-1:ℕ):ℝ):=by
   apply Nat.cast_pos.mpr;have h:=pow_succ 2 (B-1)
   rw[show (B-1)+1=B by omega] at h;have hp:0<2^(B-1):=pow_pos (by norm_num) _
   rw[h];omega
  have ep {B:ℕ} (hB:1≤B):0<1/((2^B-1:ℕ):ℝ):= div_pos one_pos (dp hB)
  have el {B:ℕ} (hB:1≤B):1/((2^B-1:ℕ):ℝ)≤1:=by
   have hp:=dp hB;rw[div_le_iff₀ hp,one_mul]
   have h:=pow_succ 2 (B-1);rw[show (B-1)+1=B by omega] at h
   have h2:0<2^(B-1):=pow_pos (by norm_num) _;have hge:1≤2^B-1:=by rw[h];omega
   exact_mod_cast hge
  have ea {B C:ℕ} (hB:1≤B) (hBC:B<C): 1/((2^C-1:ℕ):ℝ)<1/((2^B-1:ℕ):ℝ):=by
   have hp:=dp hB;have h2:2^B<2^C:=pow_lt_pow_right₀ (by norm_num:(1:ℕ)<2) hBC
   have hpB:1≤2^B:=by have:=pow_pos (by norm_num:(0:ℕ)<2) B;omega
   have hpC:1≤2^C:=by have:=pow_pos (by norm_num:(0:ℕ)<2) C;omega
   have hden:((2^B-1:ℕ):ℝ)<((2^C-1:ℕ):ℝ):= (by exact_mod_cast (show 2^B-1<2^C-1 by omega))
   exact one_div_lt_one_div_of_lt hp hden
  have ee {η:ℝ} (hη:0<η): ∃B:ℕ,1≤B∧1/((2^B-1:ℕ):ℝ)<η:=by
   obtain ⟨n,hn⟩:=exists_nat_gt (1/η+2);have hnn:(1:ℝ)<n:=by
    have h:0<1/η:=by positivity
    linarith
   have hn1:1≤n:=by exact_mod_cast hnn.le
   refine⟨n,hn1,?_⟩
   rw[div_lt_iff₀ (dp hn1)];have hnη:1+2*η<n*η:=by
    have h:=mul_lt_mul_of_pos_right hn hη;field_simp[hη.ne'] at h
    linarith
   have hpow:n≤2^n-1:=by have:=Nat.lt_two_pow_self (n:=n);omega
   have hcast:(n:ℝ)≤((2^n-1:ℕ):ℝ):=by exact_mod_cast hpow
   have:=mul_le_mul_of_nonneg_left hcast hη.le
   linarith
  let r:=LCD005_SamplingPhaseTransition.residual;have rc {s:ℝ} (hs:s<1/8) (a b:ℝ) (j:ℤ) {F G:ℝ→ℂ}
    (hF:admissible s F) (hG:admissible s G):
    r s (a•F+b•G) j=a*r s F j+b*r s G j:=by
   let E:ℝ→ℂ:=fun w => Complex.exp ((((j:ℝ)*w:ℝ):ℂ)*Complex.I);have hFi:=ri hs hF j
   have hGi:=ri hs hG j;have hpt:∀w,q w*(((a•F+b•G) w*E w).re)= a*(q w*(F w*E w).re)+b*(q w*(G w*E w).re):=by
    intro w;have h1:(a•F+b•G) w=(a:ℂ)*F w+(b:ℂ)*G w:=by
     simp[RCLike.real_smul_eq_coe_mul]
    rw[h1];have h2:((a:ℂ)*F w+(b:ℂ)*G w)*E w= (a:ℂ)*(F w*E w)+(b:ℂ)*(G w*E w):=by ring
    rw[h2,Complex.add_re,Complex.mul_re,Complex.mul_re];simp
    ring
   change (∫w in band s,q w*(((a•F+b•G) w*E w).re))/(π*gainNorm s)=_;simp only[r,LCD005_SamplingPhaseTransition.residual]
   simp_rw[hpt];rw[integral_add (hFi.const_mul a) (hGi.const_mul b)]
   simp only[integral_const_mul];ring
  have rn {s:ℝ} (hs:s<1/8) {F:ℝ→ℂ}
    (hF:admissible s F) (j:ℤ):r s (-F) j=-r s F j:=by
   simpa using rc hs (-1) 0 j hF (az s)
  have rb (s:ℝ) (hs0:0<s) (hs:s<1/8) {F:ℝ→ℂ}
    (hF:admissible s F) (j:ℤ): |r s F j| ≤1:=by
   let E:ℝ→ℂ:=fun w => Complex.exp ((((j:ℝ)*w:ℝ):ℂ)*Complex.I);let g:ℝ→ℂ:=fun w => ((q w/gainNorm s:ℝ):ℂ)*E w
   have hqcont:ContinuousOn q (band s):=qc hs;have hG:gainNorm s≠0:=(gp hs0 hs).ne'
   have hEcont:ContinuousOn E (band s):=by fun_prop
   have hgcont:ContinuousOn g (band s):=by fun_prop
   have hgmem:MemLp g 2 (volume.restrict (band s)):=mc hgcont;have hcs:=cs (s:=s) hF hgmem
   have heq:r s F j=(∫w in band s,(F w*g w).re)/π:=by
    change (∫w in band s,q w*(F w*E w).re)/(π*gainNorm s)=_;rw[mul_comm π (gainNorm s),← div_div]
    congr 1
    rw[← integral_div]
    apply setIntegral_congr_fun measurableSet_Icc;intro w _
    dsimp[g]
    rw[show F w*(((q w/gainNorm s:ℝ):ℂ)*E w)= (((q w/gainNorm s:ℝ):ℂ)*(F w*E w)) by ring,Complex.mul_re];simp;field_simp[hG]
   have h2:(∫w in band s,‖g w‖^2)=π:=by
    rw[← pq hs0 hs]
    apply setIntegral_congr_fun measurableSet_Icc;intro w hw
    have hq0:=(qp hs hw).le;have hG0:=(gp hs0 hs).le
    dsimp[g,E]
    rw[norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (div_nonneg hq0 hG0), Complex.norm_exp_ofReal_mul_I,mul_one,div_pow]
   rw[heq];rw[h2,div_self pi_pos.ne',sqrt_one] at hcs
   exact hcs
  let P:ℝ→ℕ→ℝ→(ℝ→ℂ)→Prop:=fun s n d F => admissible s F∧∀j:ℤ, |j| ≤(n:ℤ)→ |r s F j| ≤d;have fn {s:ℝ} (hs:s<1/8) {n:ℕ} {d:ℝ} {F:ℝ→ℂ}
    (h:P s n d F):P s n d (-F):=by
   rcases h with ⟨hF,hres⟩
   exact⟨an hF,fun j hj => by rw[rn hs hF j,abs_neg];exact hres j hj⟩
  have fz {s:ℝ} {n:ℕ} {d:ℝ} (hd:0≤d): P s n d (fun _:ℝ => (0:ℂ)):=by
   refine⟨az s,fun j _ => ?_⟩
   have h0:r s (fun _:ℝ => (0:ℂ)) j=0:=by
    unfold r LCD005_SamplingPhaseTransition.residual;simp
   rw[h0,abs_zero]
   exact hd
  have rcn {s:ℝ} {n B:ℕ} (hB:1≤B) {e:ℝ}
    (he:e<1/((2^B-1:ℕ):ℝ)) {F:ℝ→ℂ}
    (hF:P s n e F):
    record s (Plan.mk n B) F=fun _ => 2^(B-1)-1:=by
   funext i
   simp only[record]
   apply(bc B hB _)
   have hj: |(i.val:ℤ)-(n:ℤ)| ≤(n:ℤ):=by
    rw[abs_le];have hi:i.val<2*n+1:=by simpa[samples] using i.isLt
    constructor<;>omega
   have hle:=hF.2 ((i.val:ℤ)-(n:ℤ)) hj
   exact lt_of_le_of_lt hle he
  let S:ℝ→ℕ→ℝ→Set ℝ:=fun s n d => {x:ℝ | ∃F:ℝ→ℂ,P s n d F∧x= |center s F|};let m:ℝ→ℕ→ℝ→ℝ:=fun s n d => sSup (S s n d)
  have me {s:ℝ} {n:ℕ} {d:ℝ} (hd:0≤d):(S s n d).Nonempty:= ⟨0,⟨fun _ => 0,fz hd,by simp[center]⟩⟩;have mb (s:ℝ) (hs0:0<s) (n:ℕ) (d:ℝ):BddAbove (S s n d):= ⟨sqrt (2*s),by rintro x ⟨F,hF,rfl⟩;exact ab hs0 hF.1⟩
  have ml {s:ℝ} (hs0:0<s) {n:ℕ} {d:ℝ} {F:ℝ→ℂ}
    (hF:P s n d F): |center s F| ≤m s n d:=by
   unfold m;exact le_csSup (mb s hs0 n d) ⟨F,hF,rfl⟩
  have rm {s:ℝ} (hs0:0<s) (hs:s<1/8) {n B:ℕ} (hB:1≤B): radius s (Plan.mk n B)=m s n (1/((2^B-1:ℕ):ℝ)):=by
   let d:ℝ:=1/((2^B-1:ℕ):ℝ);let p:Plan:=Plan.mk n B
   have hdpos:0<d:=by dsimp[d];exact one_div_pos.mpr (dp hB)
   have hd0:0≤d:=hdpos.le;have hpair:∀G1 G2:ℝ→ℂ,admissible s G1→admissible s G2→ record s p G1=record s p G2→ |center s G1-center s G2| ≤2*m s n d:=by
    intro G1 G2 hG1 hG2 hrec;have hneg:=an hG2
    let H:ℝ→ℂ:=(1/2:ℝ)•G1+(1/2:ℝ)•(-G2);have hH:P s n d H:=by
     refine⟨ac s (by norm_num) (by norm_num) (by ring) hG1 hneg,?_⟩
     intro j hj;have hex:∃i:Fin (2*n+1),(i.val:ℤ)-(n:ℤ)=j:=by
      rw[abs_le] at hj;have h0:0≤j+(n:ℤ):=by omega
      refine⟨⟨(j+(n:ℤ)).toNat,?_⟩,?_⟩
      ·have h:((j+(n:ℤ)).toNat:ℤ)<((2*n+1:ℕ):ℤ):=by
        rw[Int.toNat_of_nonneg h0];push_cast;omega
       exact_mod_cast h
      ·rw[Int.toNat_of_nonneg h0];omega
     rcases hex with ⟨i,hi⟩;have hbin:binIndex B (r s G1 j)= binIndex B (r s G2 j):=by
      simpa[record,p,Plan.mk,hi] using congrFun hrec i
     have r1: |r s G1 j| ≤1:=by
      rw[← hi];exact rb s hs0 hs hG1 _
     have r2: |r s G2 j| ≤1:=by
      rw[← hi];exact rb s hs0 hs hG2 _
     have hb:=bs B hB (abs_le.mp r1).1 (abs_le.mp r1).2
      (abs_le.mp r2).1 (abs_le.mp r2).2 hbin
     have h2:(2:ℝ)/((2^B-1:ℕ):ℝ)=2*d:=by dsimp[d];ring
     have hd2: |r s G1 j-
       r s G2 j| ≤2*d:=by linarith
     have hr:=rc hs (1/2) (1/2) j hG1 hneg;rw[hr,rn hs hG2 j]
     have heq:(1/2:ℝ)*r s G1 j+
       (1/2:ℝ)*(-r s G2 j)=
       (1/2:ℝ)*(r s G1 j- r s G2 j):=by ring
     rw[heq,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤1/2)];linarith
    have hc:center s H=(center s G1-center s G2)/2:=by
     dsimp[H];rw[cc s (1/2) (1/2) hG1 hneg,cn hG2];ring
    have hle:=ml hs0 hH;rw[hc,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at hle
    linarith
   let C:(Fin (samples p)→ℕ)→Set ℝ:=fun ρ =>
    {z | ∃G:ℝ→ℂ,admissible s G∧record s p G=ρ∧z=center s G}
   let D:(Fin (samples p)→ℕ)→ℝ:=fun ρ => (sSup (C ρ)+sInf (C ρ))/2;have hupper:radius s p≤m s n d:=by
    unfold radius
    refine csInf_le ⟨0,by rintro e ⟨he,_⟩;exact he⟩ ⟨le_csSup (mb s hs0 n d) ⟨fun _ => 0,fz hd0,by simp[center]⟩,D,?_⟩
    intro F hF;let ρ:=record s p F
    have hmem:center s F ∈ C ρ:=⟨F,hF,rfl,rfl⟩;have hne:(C ρ).Nonempty:=⟨center s F,hmem⟩
    have hCup:BddAbove (C ρ):=⟨sqrt (2*s),by rintro z ⟨G,hG,_,rfl⟩;exact le_trans (le_abs_self _) (ab hs0 hG)⟩;have hClo:BddBelow (C ρ):=⟨-sqrt (2*s),by rintro z ⟨G,hG,_,rfl⟩;exact(abs_le.mp (ab hs0 hG)).1⟩
    have hwidth:sSup (C ρ)-sInf (C ρ)≤2*m s n d:=by
     have hsle:sSup (C ρ)≤sInf (C ρ)+2*m s n d:=by
      refine csSup_le hne fun z hz => ?_
      have hlow:z-2*m s n d≤sInf (C ρ):=le_csInf hne fun w hw => by
       rcases hz with ⟨G1,hG1,h1,rfl⟩;rcases hw with ⟨G2,hG2,h2,rfl⟩;have:=(abs_le.mp (hpair G1 G2 hG1 hG2 (by rw[h1,h2]))).2
       linarith
      linarith
     linarith
    rw[abs_le];constructor<;>dsimp[D]<;>
     linarith[csInf_le hClo hmem,le_csSup hCup hmem]
   have hlower:m s n d≤radius s p:=by
    unfold radius
    refine le_csInf ⟨1,by norm_num,fun _ => 0,fun F hF => ?_⟩ ?_
    ·have hs2:sqrt (2*s)≤1:=by rw[sqrt_le_iff];constructor<;>nlinarith
     simpa using (ab hs0 hF).trans hs2
    rintro e ⟨he0,D,hD⟩
    refine csSup_le (me hd0) ?_
    rintro x ⟨F,hF,rfl⟩
    by_contra hnot
    have hgt:e< |center s F| :=lt_of_not_ge hnot;have hcpos:0< |center s F| :=lt_of_le_of_lt he0 hgt
    obtain ⟨t,ht1,ht2⟩:=exists_between ((div_lt_one hcpos).mpr hgt);have ht0:0<t:=(div_nonneg he0 hcpos.le).trans_lt ht1
    let G:ℝ→ℂ:=t•F;have hGF:P s n (t*d) G:=by
     rcases hF with ⟨hFa,hFr⟩;have hadm:admissible s G:=by
      have hc:=ac s (a:=t) (b:=1-t) ht0.le (by linarith) (by ring) hFa (az s);convert hc using 1
      funext w;simp[G]
     refine⟨hadm,fun j hj => ?_⟩
     have hr:r s G j=t*r s F j:=by
      dsimp[G];simpa using rc hs t 0 j hFa hFa
     rw[hr,abs_mul,abs_of_nonneg ht0.le]
     exact mul_le_mul_of_nonneg_left (hFr j hj) ht0.le
    have htd:t*d<1/((2^B-1:ℕ):ℝ):=by
     have h:=mul_lt_mul_of_pos_right ht2 hdpos;simpa[d] using h
    have h1:=hD G hGF.1;rw[rcn hB htd hGF] at h1;have h2:=hD (-G) (an hGF.1);rw[rcn hB htd (fn hs hGF)] at h2
    have hcG:center s G=t*center s F:=by
     dsimp[G];simpa using cc s t 0 hF.1 (az s)
    rw[cn hGF.1,hcG] at h2;have hcabs: |center s G| ≤e:=by
     have h1l:=abs_le.mp h1;have h2l:=abs_le.mp h2;rw[abs_le];constructor<;>linarith[h1l.1,h1l.2,h2l.1,h2l.2]
    rw[hcG,abs_mul,abs_of_nonneg ht0.le] at hcabs;have hlt':=(div_lt_iff₀ hcpos).mp ht1
    linarith
   exact le_antisymm hupper hlower
  have ms {s:ℝ} (hs0:0<s) (hs:s<1/8): ∃η:ℝ,0<η∧∀(n:ℕ) (d:ℝ),0≤d→d<η→ m s n d<sqrt (2*s):=by
   let f:ℝ→ℝ:=fun w => q w/gainNorm s;let μ:=volume.restrict (band s)
   let c:ℝ:=(∫w in band s,f w)/π;have hf:ContinuousOn f (band s):=(qc hs).div_const _
   have hc:0<c:=by
    dsimp[c];apply div_pos _ pi_pos
    apply sp (bl hs0) ((qc hs).div_const _);intro w hw;exact div_pos (qp hs hw) (gp hs0 hs)
   let g1:ℝ→ℂ:=fun w => ((1-c*f w:ℝ):ℂ);let g0:ℝ→ℂ:=fun w => ((f w:ℝ):ℂ)
   have hg1m:MemLp g1 2 (μ):=mc
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub (hf.const_mul c)))
   have hg0m:MemLp g0 2 (μ):=mc (Complex.continuous_ofReal.comp_continuousOn hf);let R:ℝ:=sqrt ((∫w in band s,‖g1 w‖^2)/π)
   have hR2:R^2=2*s-c^2:=by
    have hint:(∫w in band s,(1-c*f w)^2)=2*s*π-2*c*(π*c)+c^2*π:=by
     rw[show (fun w => (1-c*f w)^2)=fun w => 1-(2*c)*f w+(c^2)*(f w)^2 by
       funext w;ring,
      integral_add (μ:=μ) (f:=fun w => 1-(2*c)*f w) (g:=fun w => (c^2)*(f w)^2)
       (continuousOn_const.integrableOn_Icc.sub (hf.integrableOn_Icc.const_mul (2*c))) (((hf.pow 2).integrableOn_Icc).const_mul (c^2)),
      integral_sub (μ:=μ) continuousOn_const.integrableOn_Icc (hf.integrableOn_Icc.const_mul (2*c)),integral_const_mul,integral_const_mul,
      (show (∫w in band s,(1:ℝ))=2*s*π from by rw[setIntegral_const,vb hs0,smul_eq_mul,mul_one]),
      (show (∫w in band s,f w)=π*c from by dsimp[c];field_simp[pi_ne_zero]),
      (show (∫w in band s,f w^2)=π from by dsimp[f];exact pq hs0 hs)]
    dsimp[R];rw[show (∫w in band s,‖g1 w‖^2)=∫w in band s,(1-c*f w)^2 by
     apply setIntegral_congr_fun measurableSet_Icc;intro w _;dsimp[g1];rw[Complex.norm_real,norm_eq_abs,sq_abs],
     sq_sqrt (div_nonneg (integral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)) pi_pos.le),hint]
    field_simp[pi_ne_zero];ring
   have hRlt:R<sqrt (2*s):=by
    apply(sq_lt_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)).mp
    rw[hR2,sq_sqrt (by nlinarith)];nlinarith[sq_pos_of_ne_zero hc.ne']
   let η:ℝ:=(sqrt (2*s)-R)/c
   refine⟨η,div_pos (sub_pos.mpr hRlt) hc,?_⟩
   intro n d hd0 hdlt;have hM:m s n d≤R+c*d:=by
    unfold m
    refine csSup_le (me hd0) ?_
    rintro x ⟨F,hF,rfl⟩
    have ht1: |(∫w in band s,(F w).re*(1-c*f w))/π| ≤R:=by
     convert cs (s:=s) hF.1 hg1m using 2
     congr 1
     apply setIntegral_congr_fun measurableSet_Icc;intro w _;dsimp[g1]
     rw[show F w*(((1-c*f w:ℝ)):ℂ)=(((1-c*f w:ℝ)):ℂ)*F w by ring,Complex.mul_re];simp;ring
    have hr0:r s F 0=(∫w in band s,(F w).re*f w)/π:=by
     unfold r LCD005_SamplingPhaseTransition.residual;simp only[Int.cast_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
     rw[mul_comm π (gainNorm s),← div_div];congr 1
     rw[← integral_div]
     apply setIntegral_congr_fun measurableSet_Icc;intro w _;dsimp[f];field_simp[(gp hs0 hs).ne']
    have hI0:IntegrableOn (fun w => (F w).re*f w) (band s):=by
     have hp:IntegrableOn (fun w => (F w*g0 w).re) (band s):= ((am s F hF.1).integrable_mul hg0m).re
     refine hp.congr_fun (fun w _ => ?_) measurableSet_Icc
     dsimp[g0];rw[mul_comm (F w),Complex.re_ofReal_mul];ring
    have hdiff:center s F-c*r s F 0= (∫w in band s,(F w).re*(1-c*f w))/π:=by
     unfold center;rw[hr0];have hFr:IntegrableOn (fun w => (F w).re) (band s):=by
      simpa only[RCLike.re_eq_complex_re] using hF.1.1.re
     rw[show (fun w => (F w).re*(1-c*f w))= fun w => (F w).re-c*((F w).re*f w) by funext w;ring, integral_sub hFr (hI0.const_mul c),integral_const_mul];ring
    have h1: |center s F-c*r s F 0| ≤R:=by rw[hdiff];exact ht1
    have hr: |r s F 0| ≤d:=hF.2 0 (by simp)
    calc |center s F| = |(center s F-c*r s F 0)+c*r s F 0| :=by ring_nf
     _≤ |center s F-c*r s F 0| + |c*r s F 0| :=abs_add_le _ _
     _≤R+c*d:=by
       apply add_le_add h1;rw[abs_mul,abs_of_pos hc]
       exact mul_le_mul_of_nonneg_left hr hc.le
   have hlt:R+c*d<sqrt (2*s):=by
    have hm:=mul_lt_mul_of_pos_right hdlt hc;dsimp[η] at hm;field_simp[hc.ne'] at hm;linarith
   exact lt_of_le_of_lt hM hlt
  have mv {s:ℝ} (hs0:0<s) (hs:s<1/8) (n:ℕ): ∀d1 d2 l:ℝ,0≤d1→0≤d2→0≤l→l≤1→ l*m s n d1+(1-l)*m s n d2≤m s n (l*d1+(1-l)*d2):=by
   intro d1 d2 l hd1 hd2 hl0 hl1;by_contra hnot
   let T:=l*m s n d1+(1-l)*m s n d2;let D:=m s n (l*d1+(1-l)*d2)
   let ε:=T-D;have hε:0<ε:=by dsimp[ε,T,D];linarith
   obtain ⟨x1,hx1,hc1⟩:=exists_lt_of_lt_csSup (me hd1)
    (show m s n d1-ε/2<m s n d1 by linarith)
   obtain ⟨x2,hx2,hc2⟩:=exists_lt_of_lt_csSup (me hd2)
    (show m s n d2-ε/2<m s n d2 by linarith)
   rcases hx1 with ⟨F1,hF1,rfl⟩
   rcases hx2 with ⟨F2,hF2,rfl⟩;let G1:ℝ→ℂ:=if 0≤center s F1 then F1 else-F1
   have hG1:P s n d1 G1∧center s G1= |center s F1| :=by
    dsimp[G1];split_ifs with h
    ·exact⟨hF1,by rw[abs_of_nonneg h]⟩
    ·exact⟨fn hs hF1,by rw[cn hF1.1,abs_of_neg (lt_of_not_ge h)]⟩
   let G2:ℝ→ℂ:=if 0≤center s F2 then F2 else-F2;have hG2:P s n d2 G2∧center s G2= |center s F2| :=by
    dsimp[G2];split_ifs with h
    ·exact⟨hF2,by rw[abs_of_nonneg h]⟩
    ·exact⟨fn hs hF2,by rw[cn hF2.1,abs_of_neg (lt_of_not_ge h)]⟩
   let H:ℝ→ℂ:=l•G1+(1-l)•G2;have hH:P s n (l*d1+(1-l)*d2) H:=by
    refine⟨ac s hl0 (by linarith) (by ring) hG1.1.1 hG2.1.1,?_⟩
    intro j hj;rw[rc hs l (1-l) j hG1.1.1 hG2.1.1]
    calc |l*r s G1 j+(1-l)*r s G2 j| ≤ |l*r s G1 j| + |(1-l)*r s G2 j| :=abs_add_le _ _
     _=l* |r s G1 j| +(1-l)* |r s G2 j| :=by
      rw[abs_mul,abs_mul,abs_of_nonneg hl0,abs_of_nonneg (by linarith:0≤1-l)]
     _≤l*d1+(1-l)*d2:=add_le_add
      (mul_le_mul_of_nonneg_left (hG1.1.2 j hj) hl0)
      (mul_le_mul_of_nonneg_left (hG2.1.2 j hj) (by linarith))
   have hHc:center s H=l* |center s F1| +(1-l)* |center s F2| :=by
    dsimp[H];rw[cc s l (1-l) hG1.1.1 hG2.1.1,hG1.2,hG2.2]
   have hle:=ml hs0 hH;have hnn:0≤l* |center s F1| +(1-l)* |center s F2| :=by positivity
   rw[hHc,abs_of_nonneg hnn] at hle;have hlow:l*(m s n d1-ε/2)+(1-l)*(m s n d2-ε/2)≤ l* |center s F1| +(1-l)* |center s F2| := add_le_add (mul_le_mul_of_nonneg_left hc1.le hl0) (mul_le_mul_of_nonneg_left hc2.le (by linarith))
   have hval:T-ε/2=l*(m s n d1-ε/2)+(1-l)*(m s n d2-ε/2):=by
    dsimp[T];ring
   dsimp[ε] at hval
   linarith
  have mt {s:ℝ} (hs0:0<s) (hs:s<1/8) (n:ℕ) {d' d:ℝ}
    (hd'0:0<d') (hlt:d'<d) (hd1:d≤1)
    (hsmall:m s n d'<sqrt (2*s)):m s n d'<m s n d:=by
   have hmo:sqrt (2*s)≤m s n 1:=by
    let c:ℝ:=1/sqrt (2*s);have hsc:0<sqrt (2*s):=sqrt_pos.2 (by nlinarith)
    let F:ℝ→ℂ:=fun _ => (c:ℂ);have hc2:c^2=1/(2*s):=by
     dsimp[c];field_simp[hsc.ne'];rw[sq_sqrt (by nlinarith)]
    have hnorm:(fun w:ℝ => ‖F w‖^2)=fun _ => c^2:=by
     funext w;simp[F,Complex.norm_real,norm_eq_abs,sq_abs]
    have hint:(∫w in band s,‖F w‖^2)=π:=by
     rw[hnorm,setIntegral_const,vb hs0,smul_eq_mul,hc2];field_simp[hs0.ne',pi_ne_zero]
    have hFadm:admissible s F:=by
     refine⟨continuousOn_const.integrableOn_Icc,?_,?_⟩
     ·rw[hnorm];exact continuousOn_const.integrableOn_Icc
     ·rw[hint,div_self pi_ne_zero]
    have hF:P s n 1 F:=⟨hFadm,fun j _ => rb s hs0 hs hFadm j⟩;have hcenter:center s F=sqrt (2*s):=by
     unfold center;rw[show (fun w:ℝ => (F w).re)=fun _ => c by funext w;simp[F], setIntegral_const,vb hs0,smul_eq_mul]
     dsimp[c];field_simp[hsc.ne',pi_ne_zero];rw[sq_sqrt (by nlinarith)]
    have h:=ml hs0 hF;rwa[hcenter,abs_of_pos hsc] at h
   have hle:m s n d'≤m s n d:=by
    unfold m
    apply csSup_le (me hd'0.le);rintro x ⟨F,hF,rfl⟩
    exact le_csSup (mb s hs0 n d) ⟨F,⟨hF.1,fun j hj => le_trans (hF.2 j hj) hlt.le⟩,rfl⟩
   by_cases hd:d=1
   ·subst d;exact lt_of_lt_of_le hsmall hmo
   ·by_contra hnot
    have heq:m s n d'=m s n d:=le_antisymm hle (le_of_not_gt hnot);let lam:ℝ:=(1-d)/(1-d')
    have hpos:0<1-d':=by linarith
    have hlam1:lam<1:=by dsimp[lam];rw[div_lt_one hpos];linarith
    have hlam0:0≤lam:=div_nonneg (by linarith) hpos.le;have hdeq:lam*d'+(1-lam)*1=d:=by
     dsimp[lam];field_simp[hpos.ne'];ring
    have hcon:=mv hs0 hs n d' 1 lam hd'0.le (by norm_num) hlam0 hlam1.le;rw[hdeq,heq] at hcon
    have hcon':(1-lam)*m s n 1≤(1-lam)*m s n d':=by nlinarith[hcon]
    have h1:=mul_le_mul_of_nonneg_left hmo (by linarith:0≤1-lam);have h2:(1-lam)*m s n d'<(1-lam)*sqrt (2*s):= mul_lt_mul_of_pos_left hsmall (by linarith)
    linarith
  intro t ht
  have ha : 0 < t.a := ht.2.2.1
  have hb : 0 < t.b := ht.2.2.2.1
  have hab : t.a < t.b := by
    have hratio : 29 / 10 < t.b / t.a := ht.2.2.2.2.1
    have h := (lt_div_iff₀ ha).mp hratio
    nlinarith
  intro left ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro s hs hs18 _ _
  obtain ⟨η,hηpos,hsmall⟩ := ms hs hs18
  obtain ⟨D,hD,hDlt⟩ := ee hηpos
  let e : ℕ → ℝ := fun k => 1 / ((2^k - 1 : ℕ) : ℝ)
  have hstrict : ∀ n B : ℕ, 1 ≤ B →
      radius s (Plan.mk n (B+D)) < radius s (Plan.mk n B) := by
    intro n B hB
    have hBD : 1 ≤ B+D := by omega
    have hlt : e (B+D) < e B := ea hB (by omega)
    have hBlt : e (B+D) < η := (ea hD (by omega) : e (B+D) < e D).trans hDlt
    rw [rm hs hs18 hBD, rm hs hs18 hB]
    exact mt hs hs18 n (ep hBD) hlt (el hB) (hsmall n (e (B+D)) (ep hBD).le hBlt)
  let K : ℝ := (3/2) * max t.a t.b
  have hM : 0 < max t.a t.b := ha.trans_le (le_max_left _ _)
  have hK : 0 < K := by dsimp [K]; positivity
  let A : ℝ := K * (D:ℝ) / ε
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (A^2)
  refine ⟨N+1, Nat.succ_pos _, ?_⟩
  intro C hC p hp _ hx hu
  have hA2C : A^2 < (C:ℝ) := by
    have hNC : (N:ℝ) < (C:ℝ) := by exact_mod_cast (show N < C by omega)
    linarith only [hN,hNC]
  have hCpos : (0:ℝ) < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hsqrt : 0 < sqrt (C:ℝ) := sqrt_pos.2 hCpos
  have hAsqrt : A < sqrt (C:ℝ) := (lt_sqrt hA).2 hA2C
  have hxb : RT5.x C p < K := by
    have h1 : (if left then t.a else t.b) ≤ max t.a t.b := by
      cases left <;> simp
    have h2 := (abs_lt.mp hx).2
    have h3 : t.a ≤ max t.a t.b := le_max_left _ _
    dsimp [K]
    linarith
  have hxb' : (samples p:ℝ) < K * sqrt (C:ℝ) := by
    apply (div_lt_iff₀ hsqrt).mp
    simpa [RT5.x] using hxb
  have hm1 := mul_lt_mul_of_pos_right hxb' (Nat.cast_pos.mpr hD)
  have hm2 := mul_lt_mul_of_pos_right hAsqrt (mul_pos hε hsqrt)
  have hAeq : A * ε = K * (D:ℝ) := by
    dsimp [A]
    rw [div_mul_cancel₀ _ hε.ne']
  have hxtra : (samples p:ℝ) * (D:ℝ) < ε * (C:ℝ) := by
    calc
      (samples p:ℝ) * (D:ℝ) < (K * sqrt (C:ℝ)) * (D:ℝ) := hm1
      _ = A * (ε * sqrt (C:ℝ)) := by
        rw [show (K * sqrt (C:ℝ)) * (D:ℝ) = (K * (D:ℝ)) * sqrt (C:ℝ) by ring, ← hAeq]
        ring
      _ < sqrt (C:ℝ) * (ε * sqrt (C:ℝ)) := hm2
      _ = ε * (C:ℝ) := by rw [mul_left_comm, ← sq, sq_sqrt hCpos.le]
  have hu' : (samples p:ℝ) * p.bits ≤ (1-ε) * (C:ℝ) := by
    apply (div_le_iff₀ hCpos).mp
    simpa [RT5.utilized] using hu
  refine ⟨⟨p.n,p.bits+D⟩, ⟨Nat.add_pos_left hp.1 D, ?_⟩, ?_⟩
  · have hfinal : (samples p:ℝ) * ((p.bits:ℝ) + (D:ℝ)) ≤ (C:ℝ) := by
      calc
        (samples p:ℝ) * ((p.bits:ℝ) + (D:ℝ)) =
            (samples p:ℝ) * p.bits + (samples p:ℝ) * (D:ℝ) := by ring
        _ ≤ (1-ε) * (C:ℝ) + (samples p:ℝ) * (D:ℝ) := by linarith only [hu']
        _ ≤ (C:ℝ) := by linarith only [hxtra,hε]
    change samples p * (p.bits+D) ≤ C
    exact_mod_cast hfinal
  · exact hstrict p.n p.bits (Nat.succ_le_of_lt hp.1)

end CD005BudgetInline

#print axioms CD005BudgetInline.budget_all_inline

module
public import Solutions.ProfileFlux
public import Solutions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Compression by whole-line primitive comparison

The initial primitive anchored at the observation point is bounded above by
the primitive of a step. Smooth that corner by integrating a sigmoid. The
resulting supersolution gives both (2.9) and (2.10), for arbitrary data.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε d k K H a b t : ℝ} {Y : ℝ → D d} {u : ST} {E : ℝ → ℝ}

def ramp (k x : ℝ) := log (1 + exp (k*x)) / k

theorem ramp_contact (hk : 0 < k) (t x : ℝ) :
    ContactDerivatives (fun _ => ramp k) t x 0 (sigmoid k 0)
      (k * sigmoid k 0 x * (1 - sigmoid k 0 x)) := by
  refine ⟨hasDerivAt_const _ _,Eventually.of_forall fun y => ?_,sigmoid_hasDerivAt k 0 x⟩
  have h := ((hasDerivAt_id' y).const_mul k).exp
  rw [sigmoid_exp, sub_zero]
  exact (((h.const_add 1).log (by positivity)).div_const k).congr_deriv (by field_simp)

theorem ramp_majorant (hk : 0 < k) (x : ℝ) : max x 0 ≤ ramp k x := by
  refine max_le ?_ (div_nonneg (Real.log_nonneg (by linarith [exp_pos (k*x)])) hk.le)
  rw [ramp,le_div_iff₀ hk,mul_comm]
  simpa only [log_exp] using Real.log_le_log (exp_pos (k*x))
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))

theorem HasProfile.ramp_le (hu : HasProfile ε Y u) (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    anchored (u t) x ≤ ramp k x := by
  refine le_trans ?_ (ramp_majorant hk x)
  unfold anchored
  rcases le_total 0 x with hx|hx
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hx ((hu.profile.space ht).intervalIntegrable _ _)
      ((continuous_const (y := (1:ℝ))).intervalIntegrable _ _) (fun z _ => (hu.range t ht z).2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero,
      max_eq_left hx] using hi
  rw [intervalIntegral.integral_symm,max_eq_right hx,neg_nonpos]
  exact intervalIntegral.integral_nonneg hx (fun z _ => (hu.range t ht z).1)

private theorem compression_ineq {A v n m : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : A + ε*k ≤ 4*H) (hH : 0 ≤ H) :
    A*(n*(1-n)) + ε*m - 0 ≤
      ε*(m - k*v*(1-v)) + A*(1-n-v)*(n-v) + H := by
  have hv₀ := mul_nonneg hv (sub_nonneg.mpr hv')
  have hv₁ : v*(1-v) ≤ 1/4 := by nlinarith [sq_nonneg (v-1/2)]
  linarith only [mul_le_mul_of_nonneg_right h hv₀,
    mul_le_mul_of_nonneg_left hv₁ (show 0 ≤ 4*H by positivity)]

theorem HasProfile.compress_from_positive (hu : HasProfile ε Y u) (hr : SpatialRegular u)
    (hε : 0 < ε) (ha : 0 < a) (hb : a ≤ b) (hk : 0 < k) (hH : 0 ≤ H)
    (h : ∀ t ∈ Icc a b, coeff Y t + ε*k ≤ 4*H) :
    observe (Y b) - observe (Y a) ≤ 4 * (log 2 / k + H*(b-a)) := by
  obtain ⟨M,hM,hm⟩ := coefficient_bdd hu.coeff_cont ha b
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.anchorFlux_cont ha).mono (show Icc a b ⊆ Ioi 0 from fun _ ht => ha.trans_le ht.1))
  let w : ST := fun s x => primitive ε a Y u s x - ramp k x
  have hc : Continuous (ramp k) := continuous_iff_continuousAt.mpr fun x =>
    (ramp_contact hk 0 x).space.self_of_nhds.continuousAt
  have hbnd : ∀ t ∈ Icc a b, ∀ x, w t x ≤ C := by
    intro t ht x
    have hf := hC _ ht
    rw [Real.norm_eq_abs] at hf
    unfold w primitive
    linarith only [hu.ramp_le hk (ha.trans_le ht.1) x,(le_abs_self _).trans hf]
  have h₀ : ∀ x, w a x ≤ 0 := by
    intro x
    simp only [w,primitive,anchorFlux,intervalIntegral.integral_same,add_zero,sub_nonpos]
    exact hu.ramp_le hk ha x
  have he : ∀ t ∈ Icc a b, ∀ x, w t x ≤ 0 + H*(t-a) := by
    refine parabolic_upper hε hM le_rfl hH
      ((hu.primitive_cont ha).sub (hc.comp continuous_snd).continuousOn) hbnd h₀ ?_
    intro t ht x _
    have h₁ := hu.range t (ha.trans ht.1) x
    have h₂ := sigmoid_bounds k 0 x
    let V := coeff Y t * (1-u t x-sigmoid k 0 x)
    refine ⟨_,_,_,V,(hu.primitive_contact ha ht.1 x).sub (ramp_contact hk t x),?_,?_⟩
    · unfold V
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hm t (Ioc_subset_Icc_self ht))
      rw [abs_le]
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    exact compression_ineq h₂.1.le h₂.2.le (h t (Ioc_subset_Icc_self ht)) hH
  have hf := he b (right_mem_Icc.mpr hb) 0
  simp only [w,primitive,anchored,ramp,intervalIntegral.integral_same,zero_add,mul_zero,
    exp_zero,one_add_one_eq_two] at hf
  linarith only [hu.observation hr ha hb,hf]

theorem HasProfile.compress (hu : HasProfile ε Y u) (hr : SpatialRegular u)
    (hε : 0 < ε) (ha : 0 ≤ a) (hb : a < b) (hk : 0 < k) (hH : 0 ≤ H)
    (h : ∀ t ∈ Icc a b, coeff Y t + ε*k ≤ 4*H) :
    observe (Y b) - observe (Y a) ≤ 4 * (log 2 / k + H*(b-a)) := by
  have hi : Ici (0:ℝ) ∈ 𝓝[>] a :=
    mem_of_superset self_mem_nhdsWithin (fun _ h' => ha.trans (le_of_lt h'))
  have hs := (((continuous_observe d).comp_continuousOn hu.path) a ha).mono_of_mem_nhdsWithin hi
  have hf : Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hs.tendsto.const_sub (observe (Y b)))
    ((((hf.const_sub b).const_mul H).const_add (log 2/k)).const_mul 4) ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  exact hu.compress_from_positive hr hε (ha.trans_lt hs.1) hs.2.le hk hH
    (fun t ht => h _ (Icc_subset_Icc_left hs.1.le ht))

theorem HasProfile.observe_upper (hu : HasProfile ε Y u) (hr : SpatialRegular u)
    (hε : 0 < ε) (ha : 0 ≤ a) (hb : a < b) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ t ∈ Icc a b, coeff Y t ≤ K) :
    observe (Y b) - observe (Y a) ≤ K*(b-a) + (4*log 2+1)*√(ε*(b-a)) := by
  let r := √(ε*(b-a))
  have ht := sub_pos.mpr hb
  have hp : 0 < r := by unfold r; positivity
  have hs : r^2 = ε*(b-a) := Real.sq_sqrt (by positivity)
  have he := hu.compress hr hε ha hb (inv_pos.mpr hp)
    (show 0 ≤ (K + ε*r⁻¹)/4 by positivity) (fun t ht => by linarith [h _ ht])
  refine he.trans (le_of_eq ?_)
  change _ = _ + _*r
  field_simp
  linarith only [hs]

theorem HasProfile.observe_negative (hu : HasProfile ε Y u) (hr : SpatialRegular u)
    (hε : 0 < ε) (ha : 0 ≤ a) (hb : a < b) (hk : 0 < k)
    (h : ∀ t ∈ Icc a b, coeff Y t ≤ -k) :
    observe (Y b) - observe (Y a) ≤ 4*ε*log 2/k := by
  have he := hu.compress hr hε ha hb (div_pos hk hε) (le_refl 0)
    (fun t ht => by rw [mul_div_cancel₀ _ hε.ne']; linarith [h _ ht])
  refine he.trans (le_of_eq ?_)
  simp only [zero_mul,add_zero]
  field_simp

theorem compression_goal : CompressionGoal := by
  refine ⟨4*log 2+1, by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity,?_⟩
  intro d ε hε E Y h _ a b ha hb
  have hu := h.hasProfile hε
  have hr := h.regular hε
  have he : ∀ t ∈ Icc a b, coeff Y t = F (E t) :=
    fun t ht => congrArg F (h.2.1 _ (ha.trans ht.1))
  constructor
  · intro K hK h'
    refine (hu.observe_upper hr hε ha hb K hK (fun t ht =>
      (he t ht).le.trans (h' t ht))).trans ?_
    linarith only [mul_nonneg hK (sub_nonneg.mpr hb.le)]
  intro k hk h'
  exact hu.observe_negative hr hε ha hb hk (fun t ht => (he t ht).le.trans (h' t ht))

end PeriodicFronts

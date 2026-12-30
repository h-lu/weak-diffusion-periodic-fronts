module
public import Solutions.SpatialMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two sigmoid estimates, §3.1

For a strict drift inequality the difference of the physical primitives
cannot have a maximum in the forbidden order. Perturb the inverse length
and pass to the limit to include equality.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η k s : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)}

theorem ramp_reflect (hk : 0 < k) (x : ℝ) : ramp k x - ramp k (-x) = x := by
  have he : 1 + exp (k*x) = exp (k*x) * (1 + exp (k * -x)) := by
    rw [mul_add,← exp_add,show k*x+k * -x = 0 by ring,exp_zero]
    ring
  rw [ramp,ramp,he,log_mul (by positivity) (by positivity),log_exp]
  field_simp
  ring

theorem ramp_left (hk : 0 < k) : Tendsto (ramp k) atBot (𝓝 0) := by
  have he := tendsto_exp_atBot.comp ((tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot).const_mul_atBot hk)
  unfold ramp
  simpa [Function.comp_def] using ((he.const_add 1).log (by norm_num)).div_const k

theorem ramp_deriv (hk : 0 < k) (d x : ℝ) :
    HasDerivAt (fun z => ramp k (z-d)) (sigmoid k d x) x := by
  have h := (ramp_contact hk 0 (x-d)).space.self_of_nhds
  simpa only [sigmoid,sub_zero] using h.comp_sub_const x d

def rampGap (k s : ℝ) (q : X d) (x : ℝ) :=
  s * (cumulative q x - ramp k (x-d))

namespace FullProfile

theorem rampGap_space (h : FullProfile ε Y n) (hk : 0 < k) (t x : ℝ) :
    HasDerivAt (rampGap k s (Y t)) (s * (n t x - sigmoid k d x)) x :=
  ((h.cumulative_space t x).fun_sub (ramp_deriv hk d x)).const_mul _

theorem rampGap_left (h : FullProfile ε Y n) (hk : 0 < k) (t s : ℝ) :
    Tendsto (rampGap k s (Y t)) atBot (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => x-d) atBot atBot :=
    tendsto_atBot_add_const_right _ (-d) tendsto_id
  have hc := (h.anchor_left t).const_add (sensor Y t/4)
  rw [add_neg_cancel] at hc
  unfold rampGap
  simpa only [Function.comp_def,h.cumulative_eq,sub_zero,mul_zero]
    using (hc.sub ((ramp_left hk).comp hl)).const_mul s

theorem rampGap_right (h : FullProfile ε Y n) (hk : 0 < k) (t s : ℝ) :
    Tendsto (rampGap k s (Y t)) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => d-(x-d)) atTop atBot := by
    refine tendsto_atBot.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (2*d-a)] with x hx
    linarith
  refine ((h.rampGap_left hk t s).comp hl).congr fun x => ?_
  dsimp only [Function.comp_apply,rampGap]
  rw [h.cumulative_eq,h.cumulative_eq,show d-(x-d)-d = -(x-d) by ring]
  have hf := h.reflected_anchor t (x-d)
  rw [add_sub_cancel] at hf
  congr 1
  linarith only [hf,ramp_reflect hk (x-d)]

theorem rampGap_max (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (hk : 0 < k) (hs : s ≠ 0)
    (t x : ℝ) (hx : IsLocalMax (rampGap k s (Y t)) x)
    (ht : IsLocalMax (fun r => rampGap k s (Y r) x) t) :
    0 ≤ s * (F (electric Y t) + ε*k) := by
  have hd := h.cumulative_time hc hε hη t x
  have he := ht.hasDerivAt_eq_zero ((hd.sub_const (ramp k (x-d))).const_mul s)
  have ha := ((h.space t).differentiable (by norm_num) x).hasDerivAt
  obtain ⟨hz,h₂⟩ := spatial_max_sign hx (Eventually.of_forall (h.rampGap_space hk t))
    ((ha.fun_sub (sigmoid_hasDerivAt k d x)).const_mul s)
  have hn : n t x = sigmoid k d x := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)
  rw [hn] at he
  have hp := sigmoid_bounds k d x
  apply nonneg_of_mul_nonneg_left _ (mul_pos hp.1 (sub_pos.mpr hp.2))
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos hε.le h₂]

end FullProfile

theorem Invariant.strict_ramp (h : Invariant ε η K) (hk : 0 < k) (hs : |s| = 1)
    (hF : ∀ q ∈ K, s * (F (field (base q)) + ε*k) < 0) :
    ∀ q ∈ K, ∀ x, rampGap k s q x ≤ 0 := by
  intro p hp x
  by_contra! hx
  have hc : ∀ q ∈ K, Continuous (rampGap k s q) ∧ Tendsto (rampGap k s q) atBot (𝓝 0) ∧
      Tendsto (rampGap k s q) atTop (𝓝 0) := by
    intro q hq
    obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hq
    exact ⟨continuous_iff_continuousAt.mpr fun y => (hn.rampGap_space hk 0 y).continuousAt,
      hn.rampGap_left hk 0 s,hn.rampGap_right hk 0 s⟩
  have hd : ∀ p ∈ K, ∀ q ∈ K, ∀ x, |rampGap k s p x - rampGap k s q x| ≤
      2 * dist (base p) (base q) := by
    intro u hu v hv z
    rw [rampGap,rampGap,← mul_sub,sub_sub_sub_cancel_right,abs_mul,hs,one_mul]
    exact h.cumulative_dist hu hv z
  obtain ⟨q,hq,y,hm⟩ := maximum_over_states h.compact hc hd hp hx
  obtain ⟨Y,n,hy,hn,rfl⟩ := h.traj hq
  have hs' : s ≠ 0 := by rintro rfl; norm_num at hs
  exact (hF _ hq).not_ge (hn.rampGap_max hy.1 h.visc h.relax hk hs' 0 y
    (Eventually.of_forall (hm _ hq)) (Eventually.of_forall fun a => hm _ (hy.2 a).1 y))

theorem ramp_continuousAt (hk : 0 < k) (x : ℝ) :
    ContinuousAt (fun a => ramp a x) k :=
  by
    have he : ContinuousAt (fun a : ℝ => 1 + exp (a*x)) k :=
      (continuous_const.add (Real.continuous_exp.comp
        (continuous_id'.mul continuous_const))).continuousAt
    exact (he.log (by positivity)).div continuousAt_id hk.ne'

theorem Invariant.upper_ramp (h : Invariant ε η K) (hk : 0 < k)
    (hF : ∀ q ∈ K, F (field (base q)) ≤ -(ε*k)) {q : X d} (hq : q ∈ K) (x : ℝ) :
    cumulative q x ≤ ramp k (x-d) := by
  refine ge_of_tendsto ((ramp_continuousAt hk (x-d)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio k))) ?_
  filter_upwards [Ioo_mem_nhdsLT hk] with a ha
  have he := h.strict_ramp ha.1 (s := 1) (by simp) (fun y hy => by
    linarith [hF y hy,mul_lt_mul_of_pos_left ha.2 h.visc]) q hq x
  simpa only [rampGap,one_mul,sub_nonpos] using he

theorem Invariant.lower_ramp (h : Invariant ε η K) (hk : 0 < k)
    (hF : ∀ q ∈ K, -(ε*k) ≤ F (field (base q))) {q : X d} (hq : q ∈ K) (x : ℝ) :
    ramp k (x-d) ≤ cumulative q x := by
  refine le_of_tendsto ((ramp_continuousAt hk (x-d)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi k))) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : k < a := ha
  have he := h.strict_ramp (hk.trans ha') (s := -1) (by simp) (fun y hy => by
    linarith [hF y hy,mul_lt_mul_of_pos_left ha' h.visc]) q hq x
  unfold rampGap at he
  linarith only [he]

end PeriodicFronts

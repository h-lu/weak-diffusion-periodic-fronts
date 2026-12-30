module
public import Solutions.PressureRange
public import Solutions.Itinerary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Small field oscillation gives a proportionally small feedback error
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b e σ : ℝ}

theorem both_signs {u v : ℝ} (h : ∀ e : ℝ, |e| = 1 → e*u ≤ v) : |u| ≤ v := by
  have hp := h 1 (by norm_num)
  have hn := h (-1) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

theorem signed_le (he : |e| = 1) (x : ℝ) : e*x ≤ |x| :=
  (le_abs_self _).trans_eq (by rw [abs_mul,he,one_mul])

theorem field_slope (hx : |x| ≤ 1/10) : 3-30*(x+3/50)^2 ∈ Icc (2:ℝ) 3 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)],
    by nlinarith [sq_nonneg (x+3/50)]⟩

theorem field_secant (hx : |x| ≤ 1/10) (hy : |y| ≤ 1/10) :
    ∃ k ∈ Icc (2:ℝ) 3, R x - R y = k*(x-y) := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have hs (x y : ℝ) (h : x < y) (hl : -(1/10) ≤ x) (hu : y ≤ 1/10) :
      ∃ k ∈ Icc (2:ℝ) 3, R y - R x = k*(y-x) := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope _ h continuous_R.continuousOn
      (fun z _ => (R_deriv z).differentiableAt.differentiableWithinAt)
    rw [(R_deriv z).deriv] at he
    exact ⟨_,field_slope (abs_le.mpr ⟨hl.trans hz.1.le,hz.2.le.trans hu⟩),
      ((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨k,hk,he⟩ := hs x y h hx₁ hy₂
    exact ⟨k,hk,by linarith⟩
  · exact ⟨2,⟨le_rfl,by norm_num⟩,by rw [h];ring⟩
  exact hs y x h hy₁ hx₂

def feedbackGap (p : X d) := R (stateField p) - stateSensor p

structure MiddleRange (ε η : ℝ) (K : Set (X d)) (a b : ℝ) : Prop extends Invariant ε η K where
  small : ∀ p ∈ K, |stateField p| ≤ 1/10
  bounds : ∀ p ∈ K, scaledDrift ε p ∈ Icc a b
  relaxSmall : η ≤ 1/100

namespace MiddleRange

theorem gap_bound (h : MiddleRange ε η K a b) (hp : p ∈ K) :
    |feedbackGap p| ≤ 5 * η * ε * (b-a) := by
  apply both_signs
  intro e he
  have hc : Continuous (fun x : X d => e*feedbackGap x) :=
    continuous_const.mul ((continuous_R.comp (stateField_cont d)).sub (stateSensor_cont d))
  obtain ⟨q,hq,hm⟩ := h.compact.exists_isMaxOn ⟨_,hp⟩ hc.continuousOn
  refine (show e*feedbackGap p ≤ e*feedbackGap q from hm hp).trans ?_
  obtain ⟨Y,n,hY,hn,rfl⟩ := h.traj hq
  have ht : IsLocalMax (fun t => e*(R (electric Y t) - sensor Y t)) 0 :=
    Eventually.of_forall fun t => hm (hY.2 t).1
  have hf := (R_deriv _).comp 0 (hY.1.field_deriv 0)
  have hs := hn.sensor_pressure hY.1 h.visc h.relax 0
  have hr := ht.hasDerivAt_eq_zero ((hf.fun_sub hs).const_mul e)
  let q := Y 0
  have hh := (h.bounds _ hq)
  have hz := levels_open (h.stateZ_mem hq)
  have hv := h.pressure_bounds h.bounds hq hz
  have hw := B_pos hz
  have hD := sub_nonneg.mpr (hh.1.trans hh.2)
  have hd : |stateP q (stateZ q) - B (stateZ q)*scaledDrift ε q| ≤ b-a := by
    have hu := mul_le_of_le_one_left hD (B_le_one (stateZ q))
    rw [abs_le]
    constructor <;> unfold q at * <;> linarith only [hu,hv.1,hv.2,
      mul_le_mul_of_nonneg_right hh.2 hw.le,mul_le_mul_of_nonneg_right hh.1 hw.le]
  have hε := h.visc
  have hη := h.relax
  have hnz : e ≠ 0 := by intro hz; simp [hz] at he
  have ha := (mul_eq_zero.mp hr).resolve_left hnz
  change (3-30*(stateField q+3/50)^2) * (beta*feedbackGap q/η) -
    2*ε*(stateP q (stateZ q) - B (stateZ q)*scaledDrift ε q) = 0 at ha
  have hu := congrArg abs (sub_eq_zero.mp ha)
  rw [abs_mul,abs_of_pos (show 0 < 3-30*(stateField q+3/50)^2 by
    linarith [(field_slope (h.small _ hq)).1]),abs_div,abs_mul,abs_of_pos hη,
    abs_mul,abs_of_pos (show 0 < 2*ε by positivity),beta,abs_of_pos (by norm_num : (0:ℝ)<1/5)] at hu
  refine (signed_le he _).trans ?_
  have hb := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*ε by positivity)
  have ha' := mul_le_mul_of_nonneg_right (field_slope (h.small _ hq)).1
    (show 0 ≤ 1/5*|feedbackGap q|/η by positivity)
  have hl := ha'.trans (hu.le.trans hb)
  field_simp at hl
  linarith only [hl]




theorem difference (h : MiddleRange ε η K a b) (hp : p ∈ K) (hq : q ∈ K) :
    ∃ k ∈ Icc (1/2:ℝ) 1,
      |stateSensor p - stateSensor q + k*ε*(scaledDrift ε p - scaledDrift ε q)| ≤
        10*η*ε*(b-a) := by
  obtain ⟨r,hr,he⟩ := field_secant (h.small _ hp) (h.small _ hq)
  refine ⟨2*r/7,⟨by linarith [hr.1],by linarith [hr.2]⟩,?_⟩
  have hε := h.visc
  rw [show stateSensor p - stateSensor q + 2*r/7*ε*(scaledDrift ε p - scaledDrift ε q) =
      feedbackGap q - feedbackGap p by
        unfold feedbackGap scaledDrift F
        field_simp
        linarith only [he]]
  exact (abs_sub _ _).trans (by linarith only [h.gap_bound hp,h.gap_bound hq])

theorem oscillation (h : MiddleRange ε η K a b) (hp : p ∈ K) (hq : q ∈ K) :
    |stateSensor p - stateSensor q| ≤ 2 * ε * (b-a) := by
  obtain ⟨k,hk,hu⟩ := h.difference hp hq
  have hp' := h.bounds _ hp
  have hq' := h.bounds _ hq
  have hε := h.visc
  have hD := sub_nonneg.mpr (hp'.1.trans hp'.2)
  have hl : |scaledDrift ε p - scaledDrift ε q| ≤ b-a :=
    abs_le.mpr ⟨by linarith [hp'.1,hq'.2],by linarith [hp'.2,hq'.1]⟩
  have hn : 0 < k := by linarith [hk.1]
  have hv := mul_le_mul_of_nonneg_left hl (show 0 ≤ k*ε by positivity)
  have hw := abs_sub (stateSensor p - stateSensor q + k*ε*(scaledDrift ε p - scaledDrift ε q))
    (k*ε*(scaledDrift ε p - scaledDrift ε q))
  rw [add_sub_cancel_right,abs_mul (k*ε),abs_of_pos (show 0 < k*ε by positivity)] at hw
  linarith only [hu,hv,hw,mul_le_mul_of_nonneg_right hk.2 (mul_nonneg hε.le hD),
    mul_le_mul_of_nonneg_right h.relaxSmall (mul_nonneg hε.le hD),
    mul_nonneg hε.le hD]

theorem reverse_order (h : MiddleRange ε η K a b) (hp : p ∈ K) (hq : q ∈ K)
    (he : |e| = 1) (hs : e * stateSensor q ≤ e * stateSensor p) :
    e*scaledDrift ε p ≤ e*scaledDrift ε q + 20*η*(b-a) := by
  obtain ⟨k,hk,hu⟩ := h.difference hp hq
  have hD := sub_nonneg.mpr ((h.bounds _ hp).1.trans (h.bounds _ hp).2)
  have hε := h.visc
  have hη := h.relax
  have hn : 0 < k := by linarith [hk.1]
  have hv := (signed_le he _).trans hu
  apply le_of_mul_le_mul_left _ (mul_pos hn hε)
  linarith only [hs,hv,mul_le_mul_of_nonneg_right hk.1 (show 0 ≤ η*ε*(b-a) by positivity)]

theorem drift_le (h : MiddleRange ε η K a b) (hp : p ∈ K) {C : ℝ}
    (hc : ∀ q ∈ K, pressureRatio q (stateZ q) ≤ C) :
    scaledDrift ε p ≤ C + 20*η*(b-a) := by
  obtain ⟨q,hq,hm⟩ := h.compact.exists_isMinOn ⟨_,hp⟩ (stateSensor_cont _).continuousOn
  have hv := h.reverse_order hp hq (e := 1) (by norm_num)
    (mul_le_mul_of_nonneg_left (hm hp) zero_le_one)
  obtain ⟨Y,n,hY,hn,rfl⟩ := h.traj hq
  have ht : IsLocalMin (sensor Y) 0 := Eventually.of_forall fun t => hm (hY.2 t).1
  have hu := ht.hasDerivAt_eq_zero (hn.sensor_pressure hY.1 h.visc h.relax 0)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (mul_pos (by norm_num) h.visc).ne')
  have hs := (div_le_iff₀ (B_pos (levels_open (h.stateZ_mem hq)))).mp (hc _ hq)
  have hl := le_of_mul_le_mul_left (show B (stateZ (Y 0))*scaledDrift ε (Y 0) ≤
      B (stateZ (Y 0))*C by linarith only [he,hs]) (B_pos (levels_open (h.stateZ_mem hq)))
  linarith only [hl,hv]

end MiddleRange
end PeriodicFronts


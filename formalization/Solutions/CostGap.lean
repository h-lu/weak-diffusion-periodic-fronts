module
public import Solutions.PressureSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From a one-sided inverse-slope gap to the exact observation gap
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A L : ℝ}

namespace Invariant

theorem cost_space (h : Invariant ε η K) (hp : p ∈ K) (hy : y ∈ openLevels) :
    HasDerivAt (levelCost p) (-2 * stateQ p y) y := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  have hd := ((hn.quantile_space 0 hy).differentiableAt (by simp)).hasDerivAt
  have he := ((hn.left_deriv 0 hy).const_mul (-2)).fun_add
    ((((hasDerivAt_id' y).const_sub 1).const_mul 2).fun_mul hd)
  rw [hn.stateQ_eq]
  refine (he.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · unfold Plan.slope
    ring
  simp only [levelCost,hn.stateQ_eq,hn.cumulative_eq,leftPrimitive]
  ring

theorem cost_boundary (h : Invariant ε η K) (hp : p ∈ K) :
    Tendsto (levelCost p) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  have he := ((hn.left_limit 0).const_mul (-2)).add ((hn.quantile_boundary 0).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at he
  refine he.congr' (Eventually.of_forall fun y => ?_)
  simp only [levelCost,hn.stateQ_eq,hn.cumulative_eq,leftPrimitive]
  ring

theorem sensor_cost (h : Invariant ε η K) (hp : p ∈ K) (hy : y ∈ openLevels) :
    levelCost p y ≤ stateSensor p - floorS d + 2*(1-y)*|d| := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  have hu := hn.cost_le 0 hy |d|
  rw [hn.cumulative_eq] at hu
  change _ ≤ sensor Y 0 - _ + _
  linarith only [hu,hn.anchor_floor 0]

theorem sensor_cost_eq (h : Invariant ε η K) (hp : p ∈ K) :
    levelCost p (stateZ p) = stateSensor p - floorS d + 2*(1-stateZ p)*|d| := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [levelCost,hn.stateZ_eq,hn.stateQ_eq,crossLevel,hn.quantile_level,hn.cumulative_eq]
  change _ = sensor Y 0 - _ + _
  linarith only [hn.anchor_floor 0]

theorem stateQ_deriv (h : Invariant ε η K) (hp : p ∈ K) (hy : y ∈ openLevels) :
    HasDerivAt (stateQ p) (stateV p y) y := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateQ_eq,hn.stateV_eq _ hy]
  exact ((hn.quantile_space 0 hy).differentiableAt (by simp)).hasDerivAt

theorem stateQ_zero (h : Invariant ε η K) (hp : p ∈ K) : stateQ p 0 = 0 := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateQ_eq,hn.quantile_zero]

theorem position_gap (h : Invariant ε η K) (hp : p ∈ K) (hq : q ∈ K)
    (hg : ∀ y ∈ levels, stateV p y - stateV q y ≤ -A + L/(arcWeight y)^3)
    (hy : y ∈ levels) :
    0 ≤ stateQ q y - stateQ p y - A*y - L*(-y/arcWeight y) := by
  let g := fun x => stateQ q x - stateQ p x - A*x - L*(-x/arcWeight x)
  have hd (x : ℝ) (hx : x ∈ levels) : ∃ v : ℝ, HasDerivAt g v x ∧ 0 ≤ v := by
    have hu := levels_open hx
    exact ⟨_,(((h.stateQ_deriv hq hu).fun_sub (h.stateQ_deriv hp hu)).fun_sub
      ((hasDerivAt_id' x).const_mul A)).fun_sub ((arcWeight_second hu).const_mul L),
      by rw [← mul_div_assoc,mul_neg_one,neg_div]; linarith only [hg x hx]⟩
  have hi : Icc 0 y ⊆ levels := fun _ hz => ⟨hz.1,hz.2.trans_lt hy.2⟩
  have he : g 0 = 0 := by simp [g,h.stateQ_zero hp,h.stateQ_zero hq]
  change 0 ≤ g y
  rcases hy.1.eq_or_lt with h₀|h₀
  · rw [← h₀,he]
  have hc : ContinuousOn g (Icc 0 y) :=
    fun z hz => (hd _ (hi hz)).choose_spec.1.continuousAt.continuousWithinAt
  have ht := rate_lower h₀ hc fun z hz => hd z (hi (Ioo_subset_Icc_self hz))
  linarith only [ht,he]

theorem observation_gap (h : Invariant ε η K) (hp : p ∈ K) (hq : q ∈ K)
    (hg : ∀ y ∈ levels, stateV p y - stateV q y ≤ -A + L/(arcWeight y)^3) :
    stateSensor p - stateSensor q ≤ -A*B (stateZ p) + 2*L*arcWeight (stateZ p) := by
  let H (z : ℝ) := levelCost p z - levelCost q z + A*B z - 2*L*arcWeight z
  let g (z : ℝ) := 2*(stateQ q z - stateQ p z - A*z - L*(-z/arcWeight z))
  have hd (z : ℝ) (hz : z ∈ levels) : HasDerivAt H (g z) z := by
    have hi := levels_open hz
    refine ((((h.cost_space hp hi).fun_sub (h.cost_space hq hi)).fun_add
      ((B_deriv z).const_mul A)).fun_sub ((arcWeight_deriv hi).const_mul (2*L))).congr_deriv ?_
    unfold g
    ring
  have hl : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    have ht := (((h.cost_boundary hp).sub (h.cost_boundary hq)).add
      ((B_cont.continuousWithinAt (x := 1) (s := Iio 1)).tendsto.const_mul A)).sub
      ((arcWeight_cont.continuousWithinAt (x := 1) (s := Iio 1)).tendsto.const_mul (2*L))
    rw [show B 1 = 0 by norm_num [B],show arcWeight 1 = 0 by norm_num [arcWeight,B],
      sub_zero,mul_zero,mul_zero,add_zero,sub_zero] at ht
    exact ht
  have hz := h.stateZ_mem hp
  have hi : Ico (stateZ p) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hn : ∀ z ∈ Ico (stateZ p) 1, 0 ≤ g z := fun z hy =>
    mul_nonneg (by norm_num) (h.position_gap hp hq hg (hi hy))
  have hv := setIntegral_nonneg (μ := volume) measurableSet_Ico hn
  rw [(integrate_level_deriv hz (fun z hy => hd z (hi hy)) hn hl).2] at hv
  unfold H at hv
  linarith only [hv,h.sensor_cost_eq hp,h.sensor_cost hq (levels_open hz)]

end Invariant
end PeriodicFronts


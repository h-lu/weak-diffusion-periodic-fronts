module
public import Solutions.PressureSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Small weighted spread of pressure on a complete middle set
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C e w T : ℝ}

namespace MiddleBox

theorem pair_bound (h : MiddleBox ε η K a b C) (hw : FutureWindow ε η C (b-a) w T)
    (hp : p ∈ K) (hx : x ∈ openLevels) (hy : y ∈ openLevels) :
    pressurePair w p x y ≤ 2*price C*w := by
  obtain ⟨q,hq,u,hu,v,hv,hm⟩ := h.joint_max ⟨_,hp⟩ hw.tol
  refine (hm p hp x hx y hy).trans ?_
  have h₁ (z : ℝ) (hz : z ∈ openLevels) : penalized 1 w q z ≤ penalized 1 w q u :=
    (add_le_add_iff_right (penalized (-1) w q v)).mp (hm q hq z hz v hv)
  have h₂ (z : ℝ) (hz : z ∈ openLevels) : penalized (-1) w q z ≤ penalized (-1) w q v :=
    (add_le_add_iff_left (penalized 1 w q u)).mp (hm q hq u hu z hz)
  obtain ⟨Y,n,hY,hn,rfl⟩ := h.traj hq
  have ht : IsLocalMax (fun t => pressurePair w (Y t) u v) 0 :=
    Eventually.of_forall fun t => hm _ (hY.2 t).1 u hu v hv
  have hd := ht.hasDerivAt_eq_zero ((hn.penalized_time h.visc 1 w 0 hu).fun_add
    (hn.penalized_time h.visc (-1) w 0 hv))
  rw [← mul_add] at hd
  have he := (mul_eq_zero.mp hd).resolve_left h.visc.ne'
  have hs := h.speed_bound hq (hn.stateP_smooth 0 hu) hu (by norm_num) hw h₁
  have hs' := h.speed_bound hq (hn.stateP_smooth 0 hv) hv (by norm_num) hw h₂
  have hu' := h.at_peak hq (hn.stateP_smooth 0 hu) hu hw.tol.1 h₁ (by linarith only [he,hs'])
  have hv' := h.at_peak hq (hn.stateP_smooth 0 hv) hv hw.tol.1 h₂ (by linarith only [he,hs])
  unfold pressurePair
  linarith only [hu',hv']

theorem ratio_pin (h : MiddleBox ε η K a b C) (hw : FutureWindow ε η C (b-a) w T)
    (hp : p ∈ K) (hy : y ∈ openLevels) (he : |e| = 1) :
    penalized e w p y ≤ e*scaledDrift ε p + (2*price C + 4*C)*w := by
  let M := 2*price C*w-penalized e w p y
  have hm : pressureUpper p (-e) w M := by
    intro z hz
    have hi : penalized (-e) w p z ≤ M := by
      unfold M
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
      · exact le_sub_iff_add_le'.mpr (h.pair_bound hw hp hy hz)
      rw [neg_neg]
      exact le_sub_iff_add_le.mpr (h.pair_bound hw hp hz hy)
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (B_pos hz).le
    rw [← penalized_identity _ _ _ _ hz] at h₁
    exact (sub_nonpos.mp h₁).trans (add_le_add_right
      (mul_le_of_le_one_right hw.tol.1.le (arcWeight_le z)) _)
  have hh := h.future_control hp (by rw [abs_neg,he]) hw hm
  unfold M at hh
  linarith only [hh]

end MiddleBox

def spreadCost (C : ℝ) := 2*price C + 4*C + 1

theorem spreadCost_pos (hc : 0 < C) : 0 < spreadCost C := by
  have := price_pos hc
  unfold spreadCost
  positivity

theorem MiddleBox.pin (h : MiddleBox ε η K a b C) (hw : FutureWindow ε η C (b-a) w T)
    (hp : p ∈ K) (hy : y ∈ openLevels) :
    |pressureRatio p y - scaledDrift ε p| ≤ spreadCost C*w/arcWeight y := by
  have hc := h.pos
  have hu := hw.tol.1
  have hh := price_pos hc
  have hv := arcWeight_pos hy
  have ht : 0 < (2*price C+4*C)*w := by positivity
  have hl : (2*price C+4*C)*w ≤ (2*price C+4*C)*w/arcWeight y :=
    (le_div_iff₀ hv).mpr (mul_le_of_le_one_right ht.le (arcWeight_le _))
  apply both_signs
  intro e he
  have hm := h.ratio_pin hw hp hy he
  unfold penalized at hm
  rw [spreadCost,add_mul,add_div,one_mul]
  linarith only [hl,hm]

end PeriodicFronts


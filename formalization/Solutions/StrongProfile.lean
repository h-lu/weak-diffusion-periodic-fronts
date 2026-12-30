module
public import Solutions.StrongProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds uniform over every translate of the periodic density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

theorem gate_point (c : ProfileControl ε ν M K Φ n) (t x : ℝ) :
    |n t x*(1-n t x)| ≤ K*farWeight d ν x := by
  have hr := ((c.rep.2.2.2.2 t (mem_univ _)).2.2.2.2 x).1
  rw [abs_mul,farWeight]
  rcases le_total d x with hx|hx
  · have he := (c.edge t (x-d) (sub_nonneg.mpr hx)).1
    rw [add_sub_cancel] at he
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg hr.1).trans_le hr.2)).trans he
  have he := (c.edge t (d-x) (sub_nonneg.mpr hx)).2
  rw [sub_sub_cancel] at he
  rw [abs_sub_comm x d,abs_of_nonneg (sub_nonneg.mpr hx)]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg (sub_nonneg.mpr hr.2)).trans_le
    (sub_le_self _ hr.1))).trans he

theorem density_factor (c : ProfileControl ε ν M K Φ n) (hν : 0 < ν) :
    ∃ H > (0:ℝ), ∀ t, Factor (n t) H := by
  obtain ⟨B,hb,he⟩ := c.higher 1
  let D := size₂ (farWeight d ν)
  have hD : 0 ≤ D := size₂_nn _
  have hk := c.tail
  refine ⟨1+K*D+B*D,by positivity,fun t => ?_⟩
  have ht := c.rep.2.2.2.2 t (mem_univ _)
  have hc : ContDiff ℝ 1 (deriv (n t)) := ht.2.1.deriv'
  have hf : ∀ x, |deriv (deriv (n t)) x| ≤ B*farWeight d ν x := by
    intro x
    have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans (he t x)
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hh
  refine ⟨ht.2.1,?_,(far_bound hν hc.continuous hk.le (c.slope t)).weaken ?_,
    (far_bound hν (hc.continuous_deriv (by norm_num)) hb.le hf).weaken ?_⟩
  · intro x
    have hx := (ht.2.2.2.2 x).1
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ K*D)).trans
      (le_add_of_nonneg_right (by positivity)))
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  · exact le_add_of_nonneg_left (by positivity)

theorem profile_factor (c : ProfileControl ε ν M K Φ n) (hν : 0 < ν) :
    ∃ H > (0:ℝ), ∀ t, Factor (n t) H ∧ Orders (fun x => n t x*(1-n t x)) H := by
  obtain ⟨B,hb,hg⟩ := density_factor c hν
  let A := 6*(B*(1+B))+K*size₂ (farWeight d ν)
  refine ⟨max B A,lt_max_of_lt_left hb,fun t => ⟨(hg t).weaken (le_max_left _ _),?_⟩⟩
  have hu := (hg t).mul ((Factor.const 1).sub (hg t))
  rw [abs_one] at hu
  exact (hu.jet (far_bound hν hu.smooth.continuous c.tail.le
    (gate_point c t))).orders.weaken (le_max_right _ _)

end Strong

end Attract

end PeriodicFronts

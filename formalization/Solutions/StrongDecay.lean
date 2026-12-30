module
public import Solutions.StrongJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# L² bounds for exponentially decaying derivatives in physical space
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

theorem far_int (hν : 0 < ν) (d : ℝ) : Integrable (farWeight d ν) := by
  have hh : farWeight d ν = shell d (2*ν) := by
    ext x
    rw [farWeight,shell,neg_mul]
  rw [hh]
  exact shell_int (by positivity) _

theorem far_le (hν : 0 ≤ ν) (d x : ℝ) : farWeight d ν x ≤ 1 := by
  rw [farWeight,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hν)
    (abs_nonneg _)

theorem far_mem (hν : 0 < ν) (d : ℝ) : MemLp (farWeight d ν) 2 volume := by
  exact (Bound₂.l1 (far_int hν d) (C := 1) (Eventually.of_forall fun x => by
    rw [abs_of_pos (farWeight_pos _ _ _)]
    exact far_le hν.le _ _) le_rfl).1

theorem far_bound (hν : 0 < ν) (hf : Continuous f) (hk : 0 ≤ K)
    (he : ∀ x, |f x| ≤ K*farWeight d ν x) :
    Bound₂ f (K * size₂ (farWeight d ν)) := by
  have hb : Bound₂ (farWeight d ν) (size₂ (farWeight d ν)) := ⟨far_mem hν d,le_rfl⟩
  have hh := hb.scale K
  rw [abs_of_nonneg hk] at hh
  exact hh.mono hf.aestronglyMeasurable (Eventually.of_forall fun x =>
    (he x).trans (le_abs_self _))

open SpaceJet

theorem phase_point (c : ProfileControl ε ν M K Φ n) (j : ℕ) :
    ∃ H > (0:ℝ), ∀ s t x,
      |dx j n s x - dx j n t x| ≤ H*|s-t| * farWeight d ν x := by
  obtain ⟨H,hh,he⟩ := c.higher j
  let g := fun u x => deriv (fun a => n a x) u
  have ht : ∀ t x, HasDerivAt (fun u => n u x) (g t x) t := fun t x =>
    (((c.rep.2.2.2.2 t (mem_univ _)).2.2.2.2 x).2.differentiableAt.hasDerivAt)
  refine ⟨H,hh,fun s t x => ?_⟩
  have hb : ∀ a, |dx j g a x| ≤ H*farWeight d ν x := fun a =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (he a x)
  rw [mul_right_comm]
  exact slope_bound (fun a => commute c.smooth ht j a x) hb t s

theorem phase_deriv (c : ProfileControl ε ν M K Φ n) (hν : 0 < ν) (j : ℕ) :
    ∃ L ≥ (0:ℝ), ∀ s t, Bound₂ (dx j n s - dx j n t) (L*|s-t|) := by
  obtain ⟨H,hh,he⟩ := phase_point c j
  have hc := fun s => (Edge.spaceSlice (smooth_space c.smooth j) s).continuous
  refine ⟨H*size₂ (farWeight d ν),mul_nonneg hh.le (size₂_nn _),fun s t => ?_⟩
  rw [mul_right_comm]
  exact far_bound hν ((hc s).sub (hc t)) (by positivity) (he s t)

end Strong

end Attract

end PeriodicFronts

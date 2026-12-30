module
public import Solutions.StretchedFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform all-order estimates for the transformed equation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stretched
open SpaceJet
variable {k M : ℝ} {n : ℕ}

theorem at_order (hk : 0 < k) (hM : 0 < M) (h : Through n (U : Family k M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Stretched k M, ParabolicBound (M⁻¹*M⁻¹) C
      (dx n i.u) (dx n (fun s => velocity (i,s))) := by
  obtain ⟨C,hC,hB⟩ := h.bound n le_rfl
  obtain ⟨D,hD,hE⟩ := parabolic_error hk hM h
  refine ⟨max C D,lt_max_of_lt_left hC,fun i =>
    ⟨by positivity,lt_max_of_lt_left hC,?_,(smooth_space i.smooth n).continuous,?_,
      commute i.smooth i.time_eq n,?_⟩⟩
  · intro t x
    exact (hB (i,t) x).trans (by simp)
  · intro t
    exact h.smooth.diff n (i,t)
  intro t x
  refine ⟨A (i,t) x,elliptic hk _ _,?_⟩
  have he := hE (i,t) x
  simp only [Pi.sub_apply,Pi.mul_apply,gradWeight,dx_succ (n+1),dx_succ n,dx_one] at he
  have hx := mul_le_mul_of_nonneg_right (le_max_right C D)
    (sq_nonneg (1+|deriv (dx n i.u t) x|))
  rw [sq] at hx ⊢
  exact he.trans hx

theorem spatial_estimates (hk : 0 < k) (hM : 0 < M) (n : ℕ) :
    Through n (U : Family k M) := by
  induction n with
  | zero => exact U_initial hk hM
  | succ n ih =>
    obtain ⟨C,hC,he⟩ := at_order hk hM ih
    obtain ⟨L,hL,hl⟩ := gradient_estimate (M⁻¹*M⁻¹) C (by positivity) hC
    apply ih.succ
    rw [dx_succ]
    refine Growth.of_le hL ?_
    rintro ⟨i,t⟩ x
    rw [dx_one]
    exact hl _ _ (he i) t x

theorem temporal_estimates (hk : 0 < k) (hM : 0 < M) (n : ℕ) :
    Through n (velocity : Family k M) := by
  have hu := spatial_estimates hk hM (n+2)
  have ha := (A_top hk hM hu).toThrough.mono (Nat.le_succ (n+1))
  have ht := (transport_top hk hM hu).toThrough.mono (Nat.le_succ (n+1))
  exact ((ha.mul hu.derivative).add ht).derivative.sub (force_bound hk n)

theorem estimates (hk : 0 < k) (hM : 0 < M) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ i : Stretched k M, ∀ (n : ℕ) (t x : ℝ),
      |iteratedDeriv n (i.u t) x| +
        |iteratedDeriv n (fun y => deriv (fun a => i.u a y) t) x| ≤ C n := by
  choose B hB hb using fun n => (spatial_estimates hk hM n).bound _ le_rfl
  choose D hD hd using fun n => (temporal_estimates hk hM n).bound _ le_rfl
  refine ⟨fun n => B n+D n,fun n => add_pos (hB _) (hD _),fun i n t x => ?_⟩
  have he : (fun y => deriv (fun a => i.u a y) t) = velocity (i,t) :=
    funext fun y => (i.time_eq t y).deriv
  rw [he]
  simpa only [dx,U,Pi.one_apply,mul_one] using add_le_add (hb n (i,t) x) (hd n (i,t) x)

end Stretched
end PeriodicFronts

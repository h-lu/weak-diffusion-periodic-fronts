module
public import Solutions.TwinCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact variance rate and the stationary linearized pairing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

namespace Coupling.Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem integral_growth (ha : 0 < H.amp) (hl : l ≤ r) (ht : r-l ≤ C) :
    Growth (H.integral l r) (pushC k K*C) := by
  refine ⟨h₀.integral_cont ha hl,fun x hx => (h₀.integral_bound ha hl hx).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (pushC_pos h₀.pos h₀.big).le) (Green.size_pos hx).le

theorem balance_exact (hr : Law d F w v) (ha : 0 < H.amp) (hl : l ≤ r) :
    H.balance (Reset.ρ F w v) ε l r =
      bracket (centeredTest (Reset.ρ F w v) (H.height l) (H.height r)) (H.integral l r) := by
  have hf := h₀.growth ha l
  have hg := h₀.growth ha r
  obtain ⟨M,hm⟩ := Weighted.centered_size hr hf hg
  have hi := h₀.integral_growth ha hl le_rfl
  rw [balance,spread,spread,← Weighted.centered_pair hr hf hg,
    bracket_congr (fun x hx => h₀.height_change ha hl hx),
    bracket_scale,bracket_shift hm hi (Weighted.centered_zero hr hf hg)]
  exact mul_div_cancel_left₀ _ h₀.visc.ne'

theorem balance_linear (hr : Law d F w v) (ha : 0 < H.amp) (t : ℝ) :
    bracket (centeredTest (Reset.ρ F w v) (H.height t) (H.height t))
      (linear F w (H.height t)) ≤ -(3/1000)*(∫ x in levels, (H.height t x)^2) := by
  have hs := h₀.green ha t
  have hz : H.height t 0 = 0 := profile_zero (H.first t)
  let c := center (Reset.ρ F w v) (H.height t) (H.height t)
  have ht := hr.stationary hs.domain
  apply le_trans _ (hr.coercive hs hz)
  apply le_of_eq
  have he : (fun x => centeredTest (Reset.ρ F w v) (H.height t) (H.height t) x *
      linear F w (H.height t) x) =
      fun x => Reset.form F w v (H.height t) x -
        c*(Reset.ρ F w v x * linear F w (H.height t) x) := by
    ext x
    unfold Reset.form centeredTest c
    ring
  rw [bracket,he,integral_sub (hr.form_int hs) (ht.1.const_mul c),integral_const_mul,
    ht.2,mul_zero,sub_zero]
  rfl

end Coupling.Good

end Twin

end PeriodicFronts

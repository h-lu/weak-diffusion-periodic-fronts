module
public import Solutions.TrialResponseTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bounds on the observed moment derivatives
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (Γ : Frame d a b C w G)
include Γ

theorem graph_dev (t : ℝ) (hy : y ∈ levels) : |dev (path G t) w y| ≤ b :=
  let H := Γ.graph t
  let hz := (Γ.valid t).level low_band
  bounded_diff ⟨(H.positive hy).le,(H.range _ hy).2⟩ ⟨(H.positive hz).le,(H.range _ hz).2⟩

theorem graph_flux (t : ℝ) (hy : y ∈ levels) :
    |B y * deriv (press (path G t) w) y| ≤ 2*C := by
  rw [abs_mul,abs_of_pos (B_pos (levels_open hy)),show B y = (1+y)*(1-y) by unfold B; ring,
    mul_assoc,mul_comm (1-y)]
  exact mul_le_mul (by linarith only [hy.2]) ((Γ.graph t).bound _ hy)
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hy.2.le)) two_pos.le

theorem prior_bound (t : ℝ) (hy : y ∈ levels) :
    |priorRate (path G t) w y| ≤ C+b := by
  rw [priorRate]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hy.1,abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) hy.2.le).trans (graph_dev Γ t hy)
  linarith only [h₁,graph_flux Γ t hy]

theorem after_bound (t : ℝ) (hy : y ∈ levels) :
    |afterRate (path G t) w y| ≤ (1-y)*(C+b) := by
  have he := sub_nonneg.mpr hy.2.le
  rw [afterRate_eq,abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos),abs_mul,abs_of_nonneg he,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he
  have h₁ : |(1-y)*dev (path G t) w y| ≤ b := by
    rw [abs_mul,abs_of_nonneg he]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hy.1)).trans (graph_dev Γ t hy)
  have h₂ := graph_flux Γ t hy
  linarith only [h₁,h₂,(Γ.graph t).upper,
    abs_add_le (B y * deriv (press (path G t) w) y) ((1-y)*dev (path G t) w y)]

end TrialFlow

end PeriodicFronts

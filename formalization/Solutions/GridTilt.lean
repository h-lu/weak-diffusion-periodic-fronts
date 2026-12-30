module
public import Solutions.GridFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding both relative orders of the projection on each interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ}

def front (i : ℕ) := upDiv (base-i) (base+i)
def back (j : ℕ) := if j ≤ point 90000 then 0 else
    if j ≤ point 97000 then point 27500 else point 70000
def tilt (i j : ℕ) := min (point 70000) (max (front i) (back j))

theorem front_bound (i : ℕ) : 1-val i ≤ val (front i)*(1+val i) := by
  have hh := nn i
  rw [← div_le_iff₀ (by positivity : 0 < 1+val i)]
  have he := div_high (j := base+i) (by rw [add,one]; positivity)
    (sub_le base i) le_rfl
  rwa [add,one] at he

theorem back_bound (j : ℕ) : Back (val j) (val (back j)) := by
  rw [back]
  split
  next h => exact Or.inl ((mono h).trans (by norm_num [single]))
  next =>
    split
    next h => exact Or.inr (Or.inl ⟨(mono h).trans (by norm_num [single]),by norm_num [single]⟩)
    next => exact Or.inr (Or.inr (by norm_num [single]))

theorem tilt_bounds (i j : ℕ) :
    HighZone.Front (val i) (val (tilt i j)) ∧ Back (val j) (val (tilt i j)) := by
  rcases le_total (point 70000) (max (front i) (back j)) with he|he
  · have hh : 7/10 ≤ val (tilt i j) := by rw [tilt,min_eq_left he]; norm_num [single]
    exact ⟨Or.inr hh,Or.inr (Or.inr hh)⟩
  have hl : val (front i) ≤ val (tilt i j) := by
    rw [tilt,min_eq_right he]
    exact mono (le_max_left _ _)
  have hr : val (back j) ≤ val (tilt i j) := by
    rw [tilt,min_eq_right he]
    exact mono (le_max_right _ _)
  refine ⟨Or.inl ((front_bound i).trans (mul_le_mul_of_nonneg_right hl
    (add_nonneg zero_le_one (nn _)))),?_⟩
  rcases back_bound j with hh|⟨h₁,h₂⟩|hh
  · exact Or.inl hh
  · exact Or.inr (Or.inl ⟨h₁,h₂.trans hr⟩)
  exact Or.inr (Or.inr (hh.trans hr))

end Grid

end PeriodicFronts

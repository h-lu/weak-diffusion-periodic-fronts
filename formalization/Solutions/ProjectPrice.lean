module
public import Solutions.ProjectNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An explicit cost for the nearest pressure and the third response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def projectPrice (d : ℝ) (f : Shape) (w : ℝ → ℝ) (C : ℝ) :=
  C * √((1-f.z sLow)/ratio d (f.z sLow)) /
    ((1+f.z sLow) * balanceValue d (balanceWidth d f w))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem price_denom : 0 < (1+f.z sLow) * balanceValue d (balanceWidth d f w) :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1)
    (add_pos (mul_pos (balance_pos hn hf hw) (scaled_pos hn)) (half_pos hn.1))

theorem projection_norm (hr : Regular f w) (hC : 0 < C)
    (h : ∀ x ∈ levels, 1/C ≤ press f w x) :
    |project d f w - center d f w| ≤ projectPrice d f w C * (TrialFlow.trial d f w).No := by
  have he := (projection_mass hf hw hn hC h).trans
    (mul_le_mul_of_nonneg_left (dist_norm hn hf hw hr) hC.le)
  rw [projectPrice,div_mul_eq_mul_div,le_div_iff₀ (price_denom hn hf hw)]
  linarith only [he]

theorem third_norm (hr : Regular f w) (hC : 0 < C)
    (h : ∀ x ∈ levels, 1/C ≤ press f w x) :
    |(TrialFlow.trial d f w).third| ≤
      ceiling f * projectPrice d f w C * (TrialFlow.trial d f w).Ni *
        (TrialFlow.trial d f w).No := by
  refine (third_abs hn hf hw hr).trans ?_
  exact (mul_le_mul_of_nonneg_right (projection_norm hn hf hw hr hC h)
    (mul_nonneg (ceiling_nonneg _) (Ni_nonneg _ _ _))).trans_eq (by ring)

omit hf in
theorem observed_projection (ho : Occurs d G) (t : ℝ) :
    |project d (G t) w - center d (G t) w| ≤
      projectPrice d (G t) w (Ceiling.scaled d) * (TrialFlow.trial d (G t) w).No :=
  projection_norm hn (ho.1 t) hw (occurs_regular ho hn.low hw t) (Ceiling.scaled_pos hn.low)
    (fun _ hx => (Ceiling.scaled_pressure ho hn.low hw t hx).le)

end CutCost

end PeriodicFronts

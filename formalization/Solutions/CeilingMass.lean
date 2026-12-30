module
public import Solutions.CeilingRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The complete normalized bounds in the mass comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def scaled (d : ℝ) := 4/3 * (gap d + 1 + 2*(|d|/width))

theorem scaled_eq (d : ℝ) : scaled d = bound d/width := by
  rw [scaled,bound,cap,show gap d = (sLow-floorS d)/width from rfl]
  have hp := width_pos
  field_simp
  unfold width
  ring

theorem scaled_pos (hl : floorS d < sLow) : 0 < scaled d := by
  rw [scaled_eq]
  exact div_pos (bound_pos hl) width_pos

theorem scaled_pressure (ho : Occurs d G) (hl : floorS d < sLow)
    (hw : Speed w) (t : ℝ) (hx : x ∈ levels) :
    1/scaled d < width * (G t).mean w x := by
  rw [scaled_eq,div_div_eq_mul_div]
  simpa only [one_mul,← mul_div_assoc,mul_one] using
    mul_lt_mul_of_pos_left (pressure ho hl hw t hx) width_pos

theorem scaled_exterior (ho : Occurs d G) (hl : floorS d < sLow)
    (hw : Speed w) (t : ℝ) :
    gap d ≤ scaled d * (-2 * log (1-(1-(G t).z sLow)/2)) - (1-(G t).z sLow)^2 := by
  have hi : 0 < 1+(G t).z sLow := by linarith only [((ho.1 t).level low_band).1]
  rw [scaled_eq,show 1-(1-(G t).z sLow)/2 = (1+(G t).z sLow)/2 by ring,
    Real.log_div hi.ne' (by norm_num),show gap d = (sLow-floorS d)/width from rfl,
    div_mul_eq_mul_div]
  have hp := width_pos
  field_simp
  linarith only [mass_upper ho hl hw t]

/-- One cap for the whole orbit. All four inequalities are in the units of
the original mass estimate. -/
theorem massceil (hn : Near d) (hw : Speed w) (ho : Occurs d G) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, |d|/width * ρ^2 = gap d * (1-ρ) ∧
    ∀ t : ℝ, 1-(G t).z sLow ∈ Ioc (0:ℝ) ρ ∧
      gap d ≤ scaled d * (-2 * log (1-(1-(G t).z sLow)/2)) - (1-(G t).z sLow)^2 ∧
      ∀ x ∈ levels, B x * ((G t).vel sHigh x / width) ≤ scaled d ∧
        1/scaled d ≤ width * (G t).mean w x := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := radius hn
  refine ⟨r,hr,he,fun t => ⟨⟨sub_pos.mpr ((ho.1 t).level low_band).2,
    exterior hn (ho.1 t) hr he⟩,scaled_exterior ho hn.low hw t,fun x hx =>
      ⟨?_,(scaled_pressure ho hn.low hw t hx).le⟩⟩⟩
  rw [scaled_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (velocity ho hn.low hw t high_band hx) width_pos.le

end Ceiling

end PeriodicFronts

module
public import Solutions.ResetLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds on the density between observation points
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {g u v : ℝ → ℝ} {C : ℝ}
namespace Law
variable (h : Law d f w v)
include h

omit h in
theorem level_pos {F : ℝ → ℝ} (hi : IntegrableOn F levels) (hp : ∀ x ∈ levels, 0 < F x) :
    0 < ∫ x in levels, F x := by
  have hh : levels ⊆ Function.support F := fun _ hx => (hp _ hx).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi,inter_eq_self_of_subset_right hh]
  · rw [levels,Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact LevelTransition.ae_level.mono (fun _ hx => (hp _ hx).le)

theorem U_mass : 0 < ∫ y in levels, v y*U f w y :=
  level_pos h.U_int (fun _ hy => mul_pos (h.pos hy) (U_pos h.valid h.speed hy))

theorem V_mass : 0 < ∫ y in levels, v y*V f w y :=
  level_pos h.V_int (fun _ hy => mul_pos (h.pos hy) (V_pos h.valid h.speed hy))

theorem low (hx : x ∈ levels) (hl : x ≤ f.z sLow) :
    419/1000 * (∫ y in levels, v y*U f w y) ≤ v x := by
  have hz := h.valid.level low_band
  have ha : 1 ≤ K (f.z sLow) x := by
    rw [Green.left hz hl,le_div_iff₀ (show 0 < 1+f.z sLow by linarith only [hz.1])]
    linarith only [hz.2]
  refine le_trans ?_ (h.atoms hx)
  exact (le_mul_of_one_le_right (mul_nonneg (by norm_num) h.U_mass.le) ha).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) h.V_mass.le)
      (K_nonneg (h.valid.level high_band) hx)))

theorem high (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) (hx : x ∈ levels)
    (hh : x ≤ Z f t) :
    (466/1000)/(148/100) * (∫ y in levels, v y*V f w y) ≤ v x := by
  have ha := Region.last h.valid h.region ht hl hh
  refine le_trans ?_ (h.atoms hx)
  have hp := K_nonneg (h.valid.level low_band) hx
  linarith only [mul_le_mul_of_nonneg_left ha h.V_mass.le,mul_nonneg h.U_mass.le hp]

end Law

end Reset

end PeriodicFronts

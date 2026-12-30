module
public import Solutions.Envelope
public import Solutions.SmoothVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Restoring the exterior mass in the physical norm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {ν decayRate L C a : ℝ} {v ζ : Variation}

theorem mass_le_norm (v : Variation) : |∫ z, value v z| ≤ ‖v‖ := by
  rw [WithLp.prod_norm_eq_of_L1,ambient_norm,l1_norm]
  exact abs_integral_le_integral_abs.trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)))

theorem Plan.Tangent.norm_le (hv : Tangent d ν v) (hn : 0 ≤ ν) :
    ‖v‖ ≤ vSize d ν v := by
  rw [WithLp.prod_norm_eq_of_L1,ambient_norm,l1_norm]
  have he : (∫ z, |value v z|) ≤ ∫ z, exponential d ν z * |value v z| := by
    refine integral_mono (l1_integrable v.fst.fst).abs hv.2.2.2.2 (fun z => ?_)
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg hn (abs_nonneg _)))
  unfold vSize scalar
  unfold value at he ⊢
  linarith only [he]

theorem restore_norm (p q : X d) (v ζ : Variation) :
    dist p q ≤ ‖coords p - v + (∫ z, value v z) • ζ - coords q‖ + (1+‖ζ‖)*‖v‖ := by
  let r := (∫ z, value v z) • ζ
  have hr : ‖r‖ ≤ ‖v‖*‖ζ‖ := by
    unfold r
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mass_le_norm v) (norm_nonneg _)
  rw [← dist_coords,dist_eq_norm]
  have he : coords p - coords q = (coords p - v + r - coords q) + (v-r) := by abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  linarith only [hr]

theorem envelope_segment (hr : 0 < decayRate) (ha : 0 ≤ a) (hl : a ≤ L)
    (ν s : ℝ) (x y : X d) :
    envelope ν decayRate s x y ≤ exp (decayRate*L) * envelope ν decayRate (s+a) x y := by
  have hh : 1 ≤ exp (decayRate*L) :=
    one_le_exp_iff.mpr (mul_nonneg hr.le (ha.trans hl))
  have hu (b : ℝ) : exp (b - decayRate*s) ≤ exp (decayRate*L) * exp (b - decayRate*(s+a)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hl hr.le]
  unfold envelope
  rw [mul_add,← mul_assoc,← integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (hDist_nonneg _ _))
    (integral_mono (tail_integrable _ _ _ x y)
      ((tail_integrable _ _ _ x y).const_mul _) (fun z => ?_))
  · simpa only [zero_sub,neg_mul] using hu 0
  unfold tail
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [mul_min_of_nonneg _ _ (exp_pos _).le,mul_one]
  exact le_min ((min_le_left _ _).trans hh) ((min_le_right _ _).trans (hu _))

end PeriodicFronts

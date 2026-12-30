module
public import Solutions.PotentialLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The inverse position and observation cost from the centered slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {f g : ℝ → ℝ} {r : ℝ}

def shapePosition (g : ℝ → ℝ) (r y : ℝ) := anchored g y+r*y

def shapeCost (g : ℝ → ℝ) (r y : ℝ) := -2*anchored (anchored g) y+B y*r

theorem primitive_cont (hg : ContinuousOn g openLevels) :
    ContinuousOn (anchored g) openLevels :=
  fun _ hy => (level_primitive_deriv hg hy).continuousAt.continuousWithinAt

theorem shapePosition_deriv (hg : ContinuousOn g openLevels) (r : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (shapePosition g r) (g y+r) y :=
  ((level_primitive_deriv hg hy).fun_add ((hasDerivAt_id' y).const_mul r)).congr_deriv (by ring)

theorem shapeCost_deriv (hg : ContinuousOn g openLevels) (r : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (shapeCost g r) (-2*shapePosition g r y) y := by
  refine (((level_primitive_deriv (primitive_cont hg) hy).const_mul (-2)).fun_add
    ((B_deriv y).mul_const r)).congr_deriv ?_
  unfold shapePosition
  ring

theorem shapeCost_eq (g : ℝ → ℝ) (r : ℝ) (hy : y ∈ openLevels) :
    shapeCost g r y = B y*(shapePotential g y+r) := by
  have hb := B_pos hy
  unfold shapeCost shapePotential
  field_simp

theorem shapeCost_zero (g : ℝ → ℝ) (r : ℝ) : shapeCost g r 0 = r := by
  simp [shapeCost,anchored,B]

theorem shapePosition_zero (g : ℝ → ℝ) (r : ℝ) : shapePosition g r 0 = 0 := by
  simp [shapePosition,anchored]

theorem shapePotential_zero (g : ℝ → ℝ) : shapePotential g 0 = 0 := by
  simp [shapePotential,anchored]

theorem shapePotential_even (hg : ∀ y ∈ openLevels, g (-y) = g y)
    (hy : y ∈ openLevels) : shapePotential g |y| = shapePotential g y := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
  have he (v : ℝ) (hv : v ∈ openLevels) : anchored g (-v) = -anchored g v := by
    rw [anchored_scaled,anchored_scaled g v,neg_mul]
    refine congrArg Neg.neg (congrArg (v * ·) (intervalIntegral.integral_congr ?_))
    intro a ha
    dsimp only
    rw [neg_mul,hg _ (level_scale hv ha)]
  have hh : anchored (anchored g) (-y) = anchored (anchored g) y := by
    have hf : (∫ v in (0:ℝ)..1, anchored g (-y*v)) = ∫ v in (0:ℝ)..1, -anchored g (y*v) := by
      apply intervalIntegral.integral_congr
      intro a ha
      dsimp only
      rw [neg_mul,he _ (level_scale hy ha)]
    rw [anchored_scaled,anchored_scaled _ y,hf,intervalIntegral.integral_neg,neg_mul_neg]
  rw [abs_of_nonpos h,shapePotential,shapePotential,hh,B,B,neg_sq]

theorem shapePosition_unique (hg : ContinuousOn g openLevels)
    (hf : ∀ x ∈ openLevels, HasDerivAt f (g x+r) x) (h₀ : f 0 = 0)
    (hy : y ∈ openLevels) : f y = shapePosition g r y := by
  have hI := level_integral (hg.add continuousOn_const) (y := y) hy (g := fun x => g x+r)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => g x+r) (fun _ hx => hf _ (level_segment hy hx)) hI
  rw [h₀,sub_zero,intervalIntegral.integral_add (level_integral hg hy)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm y] at he
  exact he.symm

theorem shapeCost_integral (hg : ContinuousOn g openLevels)
    (hf : EqOn f (shapePosition g r) levels) (hi : IntegrableOn f levels)
    (hr : r = 2*∫ x in levels, f x) (hy : y ∈ levels) :
    shapeCost g r y = 2*∫ x in Ico y 1, f x := by
  have ha : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (by rw [IntegrableOn,← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hi)
  have hb := ha.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hy.1 hy.2.le))
  have hc := ha.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hy.1 hy.2.le) right_mem_uIcc)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := shapeCost g r) (f' := fun x => -2*f x) (a := 0) (b := y)
    (fun x hx => by
      rw [uIcc_of_le hy.1] at hx
      have hz : x ∈ levels := ⟨hx.1,hx.2.trans_lt hy.2⟩
      rw [hf hz]
      exact shapeCost_deriv hg _ (levels_open hz)) (hb.const_mul _)
  rw [intervalIntegral.integral_const_mul,shapeCost_zero] at hd
  rw [levels,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hb hc] at hr
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.2.le]
  linarith only [hd,hr]

theorem potential_cost (hg : ContinuousOn g openLevels)
    (hf : EqOn f (shapePosition g r) levels) (hi : IntegrableOn f levels)
    (hr : r = 2*∫ x in levels, f x) (hy : y ∈ levels) :
    potential f y = shapePotential g y := by
  have hh := shapeCost_integral hg hf hi hr hy
  rw [shapeCost_eq _ _ (levels_open hy)] at hh
  rw [potential,← hr,div_mul_eq_mul_div,← hh]
  have hb := B_pos (levels_open hy)
  field_simp
  ring

end PeriodicFronts

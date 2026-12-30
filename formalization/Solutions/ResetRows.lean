module
public import Solutions.RowProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Unit row mass and uniqueness of the actual invariant probability density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open LevelTransition
local notation "lv" => volume.restrict (Ico (0:ℝ) 1)
variable {g : ℝ → ℝ}
variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem exchange (hy : y ∈ levels) (hg : ContinuousOn g levels)
    (hi : IntegrableOn (fun x => (1-x)*g x) levels) :
    (∫ x in levels, Q f w y x * g x) =
      act f w y (fun t => ∫ x in levels, obs f x t * g x) := by
  have h₀ := (obs_source hf (t := 0) ⟨le_rfl,zero_le_one⟩ hg hi).const_mul (W w 0*U f w y)
  have h₁ := (obs_source hf (t := 1) ⟨zero_le_one,le_rfl⟩ hg hi).const_mul (W w 1*V f w y)
  have hp := obs_product hf hw hy hg hi
  have he (x : ℝ) : Q f w y x * g x =
      W w 0*U f w y*(obs f x 0*g x) + W w 1*V f w y*(obs f x 1*g x) +
      ∫ t in Icc (0:ℝ) 1, coeff f w y t * (obs f x t*g x) := by
    unfold Q act
    simp only [add_mul,← integral_mul_const,mul_assoc]
  simp_rw [he]
  refine (integral_add (h₀.add h₁) hp.integral_prod_right).trans ?_
  simp only [Pi.add_apply,Function.uncurry]
  have hs := integral_integral_swap hp
  change (∫ t in Icc (0:ℝ) 1, ∫ x in levels, coeff f w y t * (obs f x t*g x)) =
    (∫ x in levels, ∫ t in Icc (0:ℝ) 1, coeff f w y t * (obs f x t*g x)) at hs
  rw [integral_add h₀ h₁,← hs,act]
  simp only [integral_const_mul]

theorem Q_total (hy : y ∈ levels) : (∫ x in levels, Q f w y x) = 1 := by
  have hi : IntegrableOn (fun x : ℝ => (1-x)*1) levels :=
    ((continuous_const.sub continuous_id').mul continuous_const).integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  have h := exchange hf hw hy (g := fun _ => 1) continuousOn_const hi
  simp only [mul_one] at h
  refine h.trans ((act_congr (G := fun _ => 1) ?_ f w y).trans (act_one hf hw hy))
  exact fun _ ht => Green.total (Z_mem hf ht)

variable (hn : Near d)
include hn

theorem Q_joint : Integrable (Function.uncurry (Q f w)) ((lv).prod lv) := by
  have hm : AEStronglyMeasurable (Function.uncurry (Q f w)) ((lv).prod lv) := by
    rw [Measure.prod_restrict]
    exact (Q_cont hf hw).aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ico)
  exact (integrable_const (μ := (lv).prod lv) (4/B (f.z sLow))).mono' hm
    (ae_pair.mono fun _ hp => Q_abs hf hw hn hp.1 hp.2)

theorem Q_col (hx : x ∈ levels) : IntegrableOn (fun y => Q f w y x) levels :=
  (integrable_const (μ := lv) (4/B (f.z sLow))).mono'
    ((Q_col_cont hf hw x hx).aestronglyMeasurable measurableSet_Ico)
    (ae_level.mono fun _ hy => Q_abs hf hw hn hy hx)

theorem rows : Rows (Q f w) 1 (4/B (f.z sLow)) :=
  ⟨div_nonneg (by norm_num) (B_pos (levels_open (hf.level low_band))).le,
   Q_joint hf hw hn,fun _ hx => Q_col hf hw hn hx,fun _ hy _ hx => Q_nonneg hf hw hn hy hx,
   fun _ hy _ hx => Q_upper hf hw hy hx,fun _ hy => Q_total hf hw hy⟩

theorem density :
    ∃ u, LevelTransition.Invariant (Q f w) u ∧
      ∀ v, LevelTransition.Invariant (Q f w) v → EqOn u v levels :=
  unique_density (rows hf hw hn) (r := 1/5) ⟨by norm_num,by norm_num⟩
    (fun _ hy _ hx => Q_common hf hw hn hy hx)

end Reset

end PeriodicFronts

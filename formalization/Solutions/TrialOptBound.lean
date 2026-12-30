module
public import Solutions.TrialCutIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform spatial Lipschitz bound for the optimized action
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem cutSlope_bound (ha : 0 < a) (hb : ∀ y ∈ levels, a ≤ press f w y)
    (hp : a ≤ p) (hl : floorWidth d a ≤ l) (hy : y ∈ Icc (0:ℝ) 1) :
    |cutSlope f w p l y| ≤ bound d a := by
  have hL := (floor_pos hn ha).trans_le hl
  rcases hy.2.eq_or_lt with rfl|he
  · simp [cutSlope,cutDiff,cutWeight,(bound_pos hn ha).le]
  have hx : y ∈ levels := ⟨hy.1,he⟩
  have hq := ha.trans_le hp
  have hu : (1-y)*velocity f w y p ∈ Icc 0 (1/a) :=
    ⟨mul_nonneg (sub_nonneg.mpr hy.2) (velocity_pos hf hw (levels_open hx) hq).le,
      (weight_bound hf hw hq hx).trans (one_div_le_one_div_of_le ha hp)⟩
  have hv := bounded_diff hu (low_weight hf hw ha hb hx)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.2)] at hv
  rw [cutSlope,cutDiff,abs_mul,abs_of_nonneg (cutWeight_mem hL hy.2).1]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (one_div_pos.mpr ha).le hv (floor_pos hn ha) hl

theorem opt_incr_le (ha : 0 < a) (hb : ∀ y ∈ levels, a ≤ press f w y)
    (hp : a ≤ p) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    optValue d f w p y - optValue d f w p x ≤ bound d a * |y-x| := by
  have hq := ha.trans_le hp
  have hl := opt_mem hn hf hw hq hy.2
  have hr := width_lower hn hf hw ha hb hp (project_level hf hy.2)
  refine (sub_le_sub (le_refl (optValue d f w p y)) (cut_maximal hn hf hw hq hx hl)).trans ?_
  rw [optValue,cut_increment hf hw hq hl.1 hx hy]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ hu =>
    (Real.norm_eq_abs _).trans_le (cutSlope_bound hn hf hw ha hb hp hr
      (uIcc_subset_Icc hx hy (uIoc_subset_uIcc hu)))

theorem opt_incr_bound (ha : 0 < a) (hb : ∀ y ∈ levels, a ≤ press f w y)
    (hp : a ≤ p) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |optValue d f w p y - optValue d f w p x| ≤ bound d a * |y-x| := by
  have h := opt_incr_le hn hf hw ha hb hp hy hx
  rw [abs_sub_comm x y] at h
  exact abs_le.mpr ⟨by linarith only [h],opt_incr_le hn hf hw ha hb hp hx hy⟩

theorem opt_space_cont (hp : 0 < p) :
    ContinuousOn (optValue d f w p) (Icc (0:ℝ) 1) := by
  obtain ⟨a,b,ha,_,hh⟩ := bracket hf hw
  have he := lt_min ha hp
  apply LipschitzOnWith.continuousOn (K := Real.toNNReal (bound d (min a p)))
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (bound_pos hn he).le]
  exact opt_incr_bound hn hf hw he (fun _ hu => (min_le_left _ _).trans (hh _ hu).1)
    (min_le_right _ _) hy hx

end TrialFlow

end PeriodicFronts

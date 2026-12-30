module
public import Solutions.TrialGraphBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform integrability on a second pressure graph
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {P : ℝ → ℝ} (g : Frame d a b C w G) (hP : PressureGraph a b C P)
include g hP

theorem row_cont (hc : c ∈ Icc a b) (t : ℝ) :
    ContinuousOn (row d (path G t) w c P) levels :=
  moving_integral_cont (F := integrand d (path G t) w) (hP.lower.trans_le hc.1)
    (integrand_cont g.near (g.valid t) g.speed continuous_fst.continuousOn
      continuous_snd.continuousOn (fun _ h => h.1) (fun _ h => h.2))
    hP.cont (fun _ hy => hP.positive hy)

omit g in
theorem graph_dist (hc : c ∈ Icc a b) (hy : y ∈ levels) :
    |P y - c| ≤ b :=
  bounded_diff ⟨(hP.positive hy).le,(hP.range y hy).2⟩ ⟨hP.lower.le.trans hc.1,hc.2⟩

theorem row_int (hc : c ∈ Icc a b) (t : ℝ) :
    IntegrableOn (row d (path G t) w c P) levels := by
  refine bounded_int (C := bound d a * b) (row_cont g hP hc t) ?_
  intro y hy
  apply le_trans _ (mul_le_mul_of_nonneg_left (graph_dist hP hc hy) (bound_pos g.near hP.lower).le)
  rw [row,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun _ hp => ?_
  rw [Real.norm_eq_abs]
  exact integrand_bound g.near (g.valid t) g.speed hP.lower (fun _ hx => ((g.graph t).range _ hx).1)
    (uIcc_subset_Icc hc (hP.range _ hy) (uIoc_subset_uIcc hp)).1 hy

theorem restTerm_cont (t : ℝ) :
    ContinuousOn (restTerm d (path G t) w P) levels :=
  ((remainder_cont g.near (g.valid t) g.speed).comp (continuousOn_id.prodMk hP.cont)
    (fun _ hy => ⟨hy,hP.positive hy⟩)).mul hP.smooth

theorem restTerm_int (t : ℝ) : IntegrableOn (restTerm d (path G t) w P) levels := by
  refine bounded_int (C := bound d a * C) (restTerm_cont g hP t) ?_
  intro y hy
  rw [restTerm,abs_mul]
  apply (mul_le_mul_of_nonneg_right (remainder_bound g.near (g.valid t) g.speed hP.lower
    (fun _ hx => ((g.graph t).range _ hx).1) (hP.range _ hy).1 hy) (abs_nonneg _)).trans
  rw [mul_assoc,mul_comm (1-y)]
  exact mul_le_mul_of_nonneg_left (hP.bound y hy) (bound_pos g.near hP.lower).le

theorem rest_bound (hc : c ∈ Icc a b) (t : ℝ) (hy : y ∈ levels) :
    |restIntegral d (path G t) w c P y| ≤ bound d a * (1-y) * b := by
  have hn := mul_nonneg (bound_pos g.near hP.lower).le (sub_nonneg.mpr hy.2.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (graph_dist hP hc hy) hn)
  rw [restIntegral,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun _ hp => ?_
  rw [Real.norm_eq_abs]
  exact remainder_bound g.near (g.valid t) g.speed hP.lower (fun _ hx => ((g.graph t).range _ hx).1)
    (uIcc_subset_Icc hc (hP.range _ hy) (uIoc_subset_uIcc hp)).1 hy

end TrialFlow

end PeriodicFronts

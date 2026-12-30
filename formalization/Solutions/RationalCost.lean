module
public import Solutions.RationalAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform pressure integral bound for the first variation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure Caps (d : ℝ) (f : Shape) (w : ℝ → ℝ) (a c : ℝ) : Prop where
  flat : 0 ≤ a
  rate : 0 ≤ c
  test : ∀ p : ℝ, 0 < p → ∀ y ∈ levels,
    |(TrialFlow.trial d f w).response p y| ≤
    clip a c (B y*reach f) p * (TrialFlow.trial d f w).Ni

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem caps_of_family (hr : Regular f w) (h : ObservationRate.Family d f w H 0 C)
    (ha : 798/1000 ≤ a) (hc : coeff H C ≤ c) : Caps d f w a c := by
  refine ⟨by linarith only [ha], (coeff_nonneg h).trans hc,fun p hp y hy => ?_⟩
  have hn' := Ni_nonneg d f w
  have hk := mul_pos hp (mul_pos (B_pos (levels_open hy)) (reach_pos hf))
  rw [clip,min_mul_of_nonneg _ _ hn']
  refine le_min ((uniform_rate hn hf hw hr hp hy).trans (mul_le_mul_of_nonneg_right ha hn')) ?_
  have hu := response hf hw h hp hy
  dsimp only at hu
  rw [mul_assoc p] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (factor_pos hk.le hk.le).le) hn')

omit hn
variable (h : Caps d f w a c)
include h

theorem Caps.row_decay (hy : y ∈ levels) (ht : 0 < t) :
    TrialFlow.project d f w * (B y*reach f) * |firstRow d f w y| ≤
      |press f w y - TrialFlow.project d f w| * budget a c t * (TrialFlow.trial d f w).Ni :=
  average_oriented h.flat h.rate (mul_pos (B_pos (levels_open hy)) (reach_pos hf)) ht
    (project_pos hf hw) (press_pos hf hw hy) (Ni_nonneg _ _ _)
    (TrialFlow.response_int hf hw hy (project_pos hf hw) (press_pos hf hw hy))
    (fun _ hx => h.test _ (pos_interval (project_pos hf hw) (press_pos hf hw hy) hx) _ hy)

theorem Caps.row_flat (hy : y ∈ levels) :
    |firstRow d f w y| ≤
      |press f w y - TrialFlow.project d f w| * (a * (TrialFlow.trial d f w).Ni) := by
  have hp := project_pos (d := d) hf hw
  have hq := press_pos hf hw hy
  rw [firstRow,← Real.norm_eq_abs,mul_comm |press _ _ _ - _|]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact (h.test _ (pos_interval hp hq (uIoc_subset_uIcc hx)) _ hy).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Ni_nonneg _ _ _))

end RationalResponse

end PeriodicFronts

module
public import Solutions.LateEnrichedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The original signal with one additional signed endpoint observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Green Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

structure Family (d : ℝ) (f : Shape) (w : ℝ → ℝ) (c H J : ℝ) : Prop where
  cut : Cubic.Cut w c
  positive : 0 < H
  top : 0 < J
  limits :
    ∃ a b, a^2+b^2 ≤ (TrialFlow.trial d f w).Ni^2 ∧
      Limits (TrialFlow.signal f w) a H 0 ∧
      Limits (fun s => -TrialFlow.signal f w s) b H 0 ∧
      supplement w (TrialFlow.signal f w) c ≤ a*J ∧
      -supplement w (TrialFlow.signal f w) c ≤ b*J

variable {J : ℝ} (hn : Near d) (hf : f.Valid d) (hw : Speed w)
  (hr : Regular f w) (hc : Cubic.Cut w c)
include hn hf hw hr hc

theorem extended (hJ : 0 < J) (hd : diag (f.z sLow) (f.z sHigh) + 16/125 ≤ J^2) :
    let U := TraceCost.field f w
    let F := TrialFlow.signal f w
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ (TrialFlow.trial d f w).Ni^2 ∧
      controls (f.z sLow) U a ∧ controls (f.z sLow) (fun y => -U y) b ∧
      supplement w F c ≤ a*J ∧ -supplement w F c ≤ b*J := by
  have hz := hf.level low_band
  have hu := law_of_smooth (regularity hr) hz (Ceiling.crossing_interior hn hf low_band).1
    (field_end hf w)
  rw [interior hf hr,sqrt_sq (Ni_nonneg _ _ _)] at hu
  have hj : Joint (f.z sLow) (TraceCost.field f w) (supplement w (TrialFlow.signal f w) c)
      J (TrialFlow.trial d f w).Ni := by
    intro v hv a b ha hb
    refine (opposed_signal hn hf hw hr hc hv ha hb).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) _) (sq_nonneg _)
  exact hj.split hu hJ

theorem of_bound (hJ : 0 < J) (hd : diag (f.z sLow) (f.z sHigh) + 16/125 ≤ J^2)
    (hH : 0 < H) (hb : ObservationRate.Bound f H) : Family d f w c H J := by
  obtain ⟨a,b,ha,hb',he,h₁,h₂,ht,hu⟩ := extended hn hf hw hr hc hJ hd
  exact ⟨hc,hH,hJ,_,_,he,
    ObservationRate.along hf ha h₁ (signal_cont hf hw)
      (fun _ hs => (field_signal hf _ hs).symm) hH hb,
    ObservationRate.along hf hb' h₂ (signal_cont hf hw).neg
      (fun _ hs => congrArg Neg.neg (field_signal hf _ hs).symm) hH hb,ht,hu⟩

end LateTrace

end PeriodicFronts

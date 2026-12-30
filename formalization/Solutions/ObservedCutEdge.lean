module
public import Solutions.ObservedCutLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An interface estimate at the two extremes of the end width
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedCut
open TrialFlow TraceCost ObservationRate Sweep CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem right_side (hr : 0 < r) (hl : r ≤ l) (hu : l ≤ ρ)
    (ha : r/2 ≤ C) (hb : ρ/2-r+r^2/ρ ≤ C) :
    r^2/(2*l) + (l-r)^2/(2*l) ≤ C := by
  have hp := hr.trans_le hl
  have ht := hp.trans_le hu
  rw [← add_div,div_le_iff₀ (by positivity)]
  rcases le_total l (2*r) with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right ha hp.le]
  have hi : 2*r^2 ≤ ρ*l := by
    linarith only [mul_le_mul h (hl.trans hu) hr.le hp.le]
  rw [← le_sub_iff_add_le',div_le_iff₀ ht] at hb
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hb hp.le,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi)]

theorem interface (hl : l ∈ Ioc (0:ℝ) 1) (hz : z ∈ levels)
    (hu : l ≤ ρ) (hm : m ≤ l)
    (h₁ : 1-z-m/2 ≤ C) (h₂ : (1-z)/2 ≤ C) (h₃ : ρ/2-(1-z)+(1-z)^2/ρ ≤ C) :
    CutCost.gain l (1-z) z + CutCost.loss l (1-z) z ≤ C := by
  rcases le_total l (1-z) with h|h
  · rw [(interface_left hl hz h).1,(interface_left hl hz h).2]
    linarith only [h₁,hm]
  rw [(interface_right hl hz h).1,(interface_right hl hz h).2]
  exact right_side (sub_pos.mpr hz.2) h hu h₂ h₃

theorem edge_cost (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
    (hm : m ≤ widthEnd d f w p)
    (h₁ : 1-f.z sLow-m/2 ≤ C) (h₂ : (1-f.z sLow)/2 ≤ C)
    (h₃ : capLength d/2-(1-f.z sLow)+(1-f.z sLow)^2/capLength d ≤ C) :
    totalChange d f w p (f.z sLow) ≤ C := by
  simp only [totalChange,W_edge hn hf hw hp]
  exact interface (end_mem hn hf hw hp) (hf.level low_band) (end_cap hn hf hw hp) hm h₁ h₂ h₃

end ObservedCut

end PeriodicFronts

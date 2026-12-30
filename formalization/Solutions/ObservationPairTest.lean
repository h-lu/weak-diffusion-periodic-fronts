module
public import Solutions.ObservationExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding both observation norms by three scalar comparisons
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure PairTest (z k l r H : ℝ) : Prop where
  level : z ∈ levels
  left : 0 ≤ l
  right : r ≤ z
  low : square z k l + 16/125 ≤ H^2
  middle : square z k r + 16/125 ≤ H^2
  upper : distance z/4 + tailLog z r ≤ H^2

variable (h : PairTest z k l r H)
include h

theorem PairTest.upper_bound (hx : x ∈ Icc 0 z) (hr : r ∈ Icc 0 x) :
    square z (1/2) x ≤ H^2 := by
  refine (square_anti h.level hx hr (le_refl (1/2))).trans ?_
  unfold square
  linarith only [h.upper]

theorem PairTest.bounds (hn : Near d) (hf : f.Valid d) (hz : f.z sLow ≤ z)
    (hh : f.z sHigh ∈ Icc l r) :
    Bound f H ∧ diag (f.z sLow) (f.z sHigh)+16/125 ≤ H^2 := by
  have hy := hf.level low_band
  have hp := (Ceiling.crossing_interior hn hf low_band).1
  have ha := hf.z_anti low_band high_band high_band.1
  refine ⟨?_,corner hy hp h.level hz ⟨(hf.level high_band).1,ha⟩ h.left h.right hh h.low h.middle⟩
  intro x hx
  have hi : x ∈ Icc 0 (f.z sLow) := ⟨(hf.level high_band).1.trans hx.1,hx.2⟩
  rcases le_total x r with he|he
  · have hu := corner hy hp h.level hz hi h.left h.right ⟨hh.1.trans hx.1,he⟩ h.low h.middle
    linarith only [hu]
  exact (diagonal_extend hy hp h.level hz hi (1/2)).trans
    (h.upper_bound ⟨hi.1,hi.2.trans hz⟩ ⟨h.left.trans (hh.1.trans hh.2),he⟩)

theorem PairTest.response (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hr : Regular f w) (hz : f.z sLow ≤ z) (hh : f.z sHigh ∈ Icc l r)
    (hp : 0 < H) (hc : 14/25*H ≤ c) (ha : min (798/1000) c ≤ a) :
    ObservedCut.Global d f w a ∧ RationalResponse.Caps d f w a c := by
  obtain ⟨h₁,h₂⟩ := h.bounds hn hf hz hh
  exact HighZone.cap_pair hn hf hw hr hp h₁ h₂ hc ha

end ObservationRate

end PeriodicFronts

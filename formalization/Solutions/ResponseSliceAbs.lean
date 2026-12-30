module
public import Solutions.ResponseMultiply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed response bounds for the full pressure interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
include hn hf hw h

theorem slice_abs (hp : 0 < p) (he : p ≤ q) (hl : 0 < l)
    (hwid : ∀ t ∈ Icc p q, l ≤ widthEnd d f w t)
    (hx : x ∈ levels) (hs : Allows H X C
      (ShareBound.average (p*(B x*reach f)) (q*(B x*reach f))) V) :
    |slice d f w p q x| ≤ (q-p)*cutWeight l x*(V*(TrialFlow.trial d f w).Ni) := by
  have hi := continuous_blend hn hf hw hp he hx
  obtain ⟨a,b,hg,h₁,h₂⟩ := h.pair
  have ht := Ni_nonneg d f w
  have hc := mul_nonneg h.gap ht
  have hB := mul_pos (B_pos (levels_open hx)) (reach_pos hf)
  have hk := (cutWeight_mem hl hx.2.le).1
  have hr {t : ℝ} (hv : 0 < t) := ShareBound.signed hf hw h₁ h₂ h.positive h.extent hc
    ((le_abs_self _).trans h.error) hc ((neg_le_abs _).trans h.error) hx hv
  rw [slice,abs_le']
  constructor
  · refine weighted_interval hp he hB hk hi ?_ ht hg hs
    intro t hu
    have hv := hp.trans_le hu.1
    have hj := mul_pos hv hB
    rw [blend,TrialFlow.weighted,← response_eq hf hw hx hv]
    have hb := (hr hv).1
    simp only [mul_assoc t] at hb
    exact multiply h₁.pos h₂.pos h.positive h.extent (average_pos hj.le hj.le).le
      (factor_bound hn hf hw hx hv hl (hwid t hu)) hb
  rw [← intervalIntegral.integral_neg]
  refine weighted_interval hp he hB hk hi.neg ?_ ht ((add_comm _ _).le.trans hg) hs
  intro t hu
  have hv := hp.trans_le hu.1
  have hj := mul_pos hv hB
  rw [blend,TrialFlow.weighted,← response_eq hf hw hx hv,← mul_neg]
  have hb := (hr hv).2
  simp only [mul_assoc t] at hb
  exact multiply h₂.pos h₁.pos h.positive h.extent (average_pos hj.le hj.le).le
    (factor_bound hn hf hw hx hv hl (hwid t hu)) hb

end ResponseChord

end PeriodicFronts

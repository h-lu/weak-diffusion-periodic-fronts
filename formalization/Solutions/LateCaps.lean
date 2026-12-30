module
public import Solutions.LateResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Attaching the joint trace estimates to the spatial integral bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Cubic ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}
variable {J : ℝ}

open RationalResponse

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
variable (h : Family d f w c H H)
include h

theorem Family.global_bound (hu : 14/25*H ≤ J) :
    ObservedCut.Global d f w J := by
  have hi := h.positive
  have hc : 0 ≤ 14/25*H := by positivity
  refine ⟨hc.trans hu,fun p x hp hx => ?_⟩
  have hg := mul_pos (mul_pos hp (B_pos (levels_open hx))) (reach_pos hf)
  have he := mul_le_of_le_one_right hc (factor_one hg.le hg.le)
  exact (h.response hf hw hp hx).trans (mul_le_mul_of_nonneg_right
    (he.trans hu) (Ni_nonneg _ _ _))

theorem Family.caps (hj : ObservedCut.Global d f w J)
    (hu : 14/25*H ≤ u) : Caps d f w J u := by
  have hi := h.positive
  refine ⟨hj.nonneg,le_trans (by positivity) hu,fun p hp y hy => ?_⟩
  have hn' := Ni_nonneg d f w
  have hk := mul_pos hp (mul_pos (B_pos (levels_open hy)) (reach_pos hf))
  rw [clip,min_mul_of_nonneg _ _ hn']
  refine le_min (hj.point hp hy) ?_
  have hv := h.response hf hw hp hy
  dsimp only at hv
  rw [mul_assoc p] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
    (factor_pos hk.le hk.le).le) hn')

omit h in
theorem unified (hn : Near d) (hr : Regular f w) (hH : 0 < H)
    (hb : ObservationRate.Bound f H)
    (hd : diag (f.z sLow) (f.z sHigh) + 16/125 ≤ H^2)
    (hu : 14/25*H ≤ u) :
    ObservedCut.Global d f w u ∧ Caps d f w u u := by
  obtain ⟨c,hc⟩ := exists_cut hw
  have h := of_bound hn hf hw hr hc hH hd hH hb
  have hj := h.global_bound hf hw hu
  exact ⟨hj,h.caps hf hw hj hu⟩

end LateTrace

end PeriodicFronts

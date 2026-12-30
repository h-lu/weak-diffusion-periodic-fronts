module
public import Solutions.HighDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous diagonal and global response bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cap_pair (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < H) (hb : ObservationRate.Bound f H)
    (hd : diag (f.z sLow) (f.z sHigh)+16/125 ≤ H^2)
    (hu : 14/25*H ≤ c) (ha : min (798/1000) c ≤ a) :
    ObservedCut.Global d f w a ∧ RationalResponse.Caps d f w a c := by
  obtain ⟨x,hx⟩ := Cubic.exists_cut hw
  have h := LateTrace.of_bound hn hf hw hr hx hp hd hp hb
  have hj := h.global_bound hf hw hu
  have hg := ObservedCut.of_ceiling hn hf hw hr
  have he : ObservedCut.Global d f w a := by
    refine ⟨(le_min (by norm_num) hj.nonneg).trans ha,?_⟩
    intro p y hp' hy
    have hi := Ni_nonneg d f w
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hi)
    rw [min_mul_of_nonneg _ _ hi]
    exact le_min ((hg.point hp' hy).trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) hi)) (hj.point hp' hy)
  exact ⟨he,h.caps hf hw he hu⟩

variable (h : Zone d f w)
include h

theorem Zone.caps (hp : 0 < H) (hh : distance (f.z sLow)/4+1/9 ≤ H^2)
    (hu : 14/25*H ≤ c) (ha : min (798/1000) c ≤ a) :
    ObservedCut.Global d f w a ∧ RationalResponse.Caps d f w a c :=
  cap_pair h.near h.valid h.speed h.regular hp (h.bound hh) (h.diagonal_high.trans hh) hu ha

end HighZone

end PeriodicFronts

module
public import Solutions.GridCenterTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure chosen by projection compared with an interior trial
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {s₀ t₀ j₀ : ℕ}

variable (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include h hn hf hw

theorem Inside.project_low (ho : TrialFlow.project d f w < center d f w)
    (hp : Hit P p) (ht : 0 < p) (hs : p*Sweep.reach f ≤ val s₀)
    (he : S.insideLow P s₀ j S.crossing.lo = true) : p < TrialFlow.project d f w := by
  obtain ⟨hi,hh⟩ := h.inner_low hn hf hw hp ht hs he
  have hz := levels_open (hf.level low_band)
  have ha := (content_inc hf hw ht).monotoneOn (levels_open hi) hz (h.crossing hf).1
  by_contra! hv
  have hb := content_anti hf hw hz (project_pos hf hw) ht hv
  exact hh.not_ge (ha.trans (hb.trans (order_below hn hf hw ho).2))

theorem Inside.project_high (ho : center d f w < TrialFlow.project d f w)
    (hp : Hit P p) (ht : 0 < p) (hs : val s₀ ≤ p*Sweep.reach f)
    (he : S.insideHigh P s₀ S.crossing.hi = true) : TrialFlow.project d f w < p := by
  obtain ⟨hi,hh⟩ := h.inner_high hn hf hw hp hs he
  have hz := levels_open (hf.level low_band)
  have ha := (content_inc hf hw ht).monotoneOn hz (levels_open hi) (h.crossing hf).2
  by_contra! hv
  have hb := content_anti hf hw hz ht (project_pos hf hw) hv
  exact hh.not_ge ((order_above hn hf hw ho).2.trans (hb.trans ha))

end Grid

end PeriodicFronts

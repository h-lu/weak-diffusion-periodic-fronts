module
public import Solutions.ShareLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Keeping the signed observation and local gap estimates separate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShareBound
open TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {E : ℝ} (hf : f.Valid d) (hw : Speed w)
  (h : Limits (TrialFlow.signal f w) a H X)
  (h' : Limits (fun s => -TrialFlow.signal f w s) b H X)
  (hH : 0 ≤ H) (hX : 0 ≤ X)
  (hc : 0 ≤ C) (hk : localGap w (TrialFlow.signal f w) ≤ C)
  (he : 0 ≤ E) (hl : -localGap w (TrialFlow.signal f w) ≤ E)
include hf hw h h' hH hX hc hk he hl

theorem signed (hx : x ∈ levels) (hp : 0 < p) :
    let R := (TrialFlow.trial d f w).response p x
    let g := p * B x * reach f
    R ≤ upper a b C H X (average g g) ∧ -R ≤ upper b a E H X (average g g) := by
  obtain ⟨c,ht⟩ := Cubic.exists_cut hw
  have hv := velocity_pos hf hw (levels_open hx) hp
  have hm := weight_lower hf hw hv
  have hu := (share_bounds hf hw hv).1
  have hj := response_decompose (d := d) hf ht hp hx
  dsimp only at hj ⊢
  have h₁ := h'.back_cost hf hv hw hH hX
  have h₂ := h'.front_cost hf hv ht hH hX
  rw [back_negative] at h₁
  rw [front_negative] at h₂
  have hr := at_pressure hf hw (levels_open hx) hp
  constructor
  · refine le_trans ?_ (upper_mono a b C H X hr)
    exact assemble (h.front_cost hf hv ht hH hX) h₁ hu hm hc hk (by linarith only [hj])
  refine le_trans ?_ (upper_mono b a E H X hr)
  exact assemble h₂ (h.back_cost hf hv hw hH hX) hu hm he hl (by linarith only [hj])

end ShareBound

end PeriodicFronts

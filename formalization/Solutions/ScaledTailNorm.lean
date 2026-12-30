module
public import Solutions.ScaledTailEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exterior norm bound from scaled data and interval endpoints
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {A₀ B₀ u₀ v₀ : ℝ}

open WidthBound

theorem Data.norm (hp : Recur.Peak d w G) (h : Data d (G 0) w q m c a b s t)
    (hl : 0 < l) (hl' : l ≤ capLength d) (hρ : capLength d ≤ ρ)
    (hr : 1-(G 0).z sLow ≤ r) (he : r ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : TailTest a s (77/200) l r u) (h₂ : TailTest b t 1 l r v)
    (hT : 0 ≤ T) (ht : cost ρ r (u+v) ≤ 8*(2-r)*T^2) :
    CutCost.tailNorm d (G 0) w ≤ T := by
  have hf := hp.occurs.1 0
  have hx := sub_pos.mpr (hf.level low_band).2
  have ha := h₁.total h.big h.negSlope (by norm_num) hl hl' hx hr
  have hb := h₂.total h.small h.posSlope one_pos hl hl' hx hr
  rw [one_mul] at hb
  exact cost_upper (add_nonneg hu hv) (hl.le.trans hl') hρ hx.le hr he
    (Budget.estimate hp.near hf hp.speed (h.budget hp) ha hb) ht hT

theorem neg_slope (hc : 0 ≤ c) (hs : 0 ≤ s) (he : 2*s ≤ 1+c) (hh : s ≤ 273/200) :
    Shrink c s := by
  let u := max 0 (s-1/2)
  have hu : u ≤ c/2 := max_le (by linarith) (by linarith)
  have ht : u ≤ 173/200 := max_le (by norm_num) (by linarith)
  have h₀ : 0 ≤ u := le_max_left _ _
  exact WidthBound.shrink (v := 0) h₀ hu hs
    (by linarith only [show s-1/2 ≤ u from le_max_right _ _])
    (by linarith only [pow_le_pow_left₀ h₀ ht 2])

end ScaledTail

end PeriodicFronts

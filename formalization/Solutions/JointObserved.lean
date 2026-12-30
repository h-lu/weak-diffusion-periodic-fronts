module
public import Solutions.JointNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Explicit subtraction in the simultaneous exterior estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def amount (d : ℝ) (f : Shape) :=
  gap d + tariff f * (1-f.z sLow)^2

def bound (d : ℝ) (f : Shape) :=
  Ceiling.scaled d / (1+f.z sLow)

def allowance (d : ℝ) (f : Shape) :=
  4 * bound d f * amount d f - amount d f ^ 2 / (1-f.z sLow)

theorem charge_budget (hf : f.Valid d) :
    4 * budget f (bound d f) = allowance d f := by
  have he : amount d f = 2*tail f (f.z sLow) := (tail_crossing hf).symm
  rw [allowance,he,budget,potential]
  ring

theorem strict_saving (hn : Near d) (hf : f.Valid d) :
    allowance d f < 4 * bound d f * amount d f := by
  have hz := sub_pos.mpr (hf.level low_band).2
  have he := add_pos hn.1 (mul_pos (tariff_pos hf) (sq_pos_of_pos hz))
  exact sub_lt_self _ (div_pos (sq_pos_of_pos he) hz)

theorem improvement (hf : f.Valid d) :
    allowance d f ≤ 4 * bound d f ^ 2 * (1-f.z sLow) := by
  rw [← charge_budget hf,budget_identity hf]
  have he := div_nonneg (sq_nonneg (bound d f*(1-f.z sLow)-tail f (f.z sLow)))
    (sub_nonneg.mpr (hf.level low_band).2.le)
  linarith only [he]

theorem observed (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ)
    (hne : project d (G t) w ≠ center d (G t) w) :
    ratio d ((G t).z sLow) * total d (G t) w ^ 2 ≤
      allowance d (G t) * (TrialFlow.trial d (G t) w).No^2 := by
  rw [← charge_budget (ho.1 t)]
  exact total_sq hn (ho.1 t) hw (occurs_regular ho hn.low hw t)
    (fun _ hx => uniform_bound hn hw ho t hx) hne

theorem peak (h : Recur.Peak d w G)
    (hne : project d (G 0) w ≠ center d (G 0) w) :
    ratio d ((G 0).z sLow) * total d (G 0) w ^ 2 ≤
      allowance d (G 0) * (TrialFlow.trial d (G 0) w).No^2 :=
  observed h.near h.speed h.occurs 0 hne

end JointMass

end PeriodicFronts

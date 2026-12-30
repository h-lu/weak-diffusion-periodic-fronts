module
public import Solutions.TrialOuterIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The full differential identity on every sampled canonical limit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem sample_identity (hn : Near d) (h : SampleLimit A W k M G) (hw : Speed w) :
    Identity (along d G w) := by
  obtain ⟨a,b,C,Γ⟩ := frame_exists hn h hw
  intro t
  exact (entropy_rate h hn hw t).congr_deriv
    (payoff_identity hn (Γ.valid t) hw (occurs_regular h.occurs hn.low hw (rescaled t))
      (speed_int Γ h t (Γ.graph t)))

theorem sample_entropy (hn : Near d) (h : SampleLimit A W k M G) (hw : Speed w) :
    OnLimit d w G (along d G w) ∧ Entropy (along d G w) :=
  ⟨on_limit hn hw h.occurs,(entropy_iff hn hw h.occurs).mpr (sample_identity hn h hw)⟩

end TrialFlow

end PeriodicFronts

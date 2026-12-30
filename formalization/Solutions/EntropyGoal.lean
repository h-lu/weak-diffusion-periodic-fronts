module
public import Solutions.TrialSamePayoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The frozen entropy goal for all realized limits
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

theorem realized_identity (hn : Near d) (hw : Speed w) (ho : Occurs d G) :
    Identity (along d G w) := by
  obtain ⟨_,_,_,_,U,h,he⟩ := ho.extract hn.low
  obtain ⟨a,b,C,Γ⟩ := frame_exists hn h hw
  have hh (t : ℝ) : (along d G w t).H = (along d U w t).H :=
    (Transfer.H_eq (he (rescaled t)) d w).symm
  intro t
  have hs : SameShape (path U t) (path G t) := he (rescaled t)
  have hi := Transfer.speed_int hs hn (Γ.valid t) hw (speed_int Γ h t (Γ.graph t))
  exact ((entropy_rate h hn hw t).congr_of_eventuallyEq
    (Eventually.of_forall hh)).congr_deriv
      ((Transfer.payoff_eq hs hn (Γ.valid t) hw).trans
        (payoff_identity hn (ho.1 (rescaled t)) hw
          (occurs_regular ho hn.low hw (rescaled t)) hi))

theorem realized_entropy (hn : Near d) (hw : Speed w) (ho : Occurs d G) :
    OnLimit d w G (along d G w) ∧ Entropy (along d G w) :=
  ⟨on_limit hn hw ho,(entropy_iff hn hw ho).mpr (realized_identity hn hw ho)⟩

theorem _root_.PeriodicFronts.entropy_goal : EntropyGoal :=
  fun _ hn _ hw _ ho _ => ⟨_,realized_entropy hn hw ho⟩

end TrialFlow

end PeriodicFronts

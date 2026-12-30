module
public import Solutions.TrialControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The entropy vanishes along the full sequence of vanishing gradient norms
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

theorem uniform_control (hn : Near d) (hw : Speed w) (ho : Occurs d G) :
    ∃ C, 0 < C ∧ ∀ t, let b := along d G w t
      b.H^2 ≤ C*(b.Ni^2 + b.No^2) := by
  obtain ⟨a,b,ha,hb,h⟩ := uniform_press hn ho hw
  have hp := penalty_pos hn ha
  exact ⟨4/penalty d a^2, by positivity,fun t =>
    entropy_gradient hn (ho.1 _) hw (occurs_regular ho hn.low hw (rescaled t)) ha hb (h _)⟩

theorem vanishing (hn : Near d) (hw : Speed w) (ho : Occurs d G) {ι : Type} {L : Filter ι}
    (T : ι → ℝ) (h : Tendsto (fun i => (along d G w (T i)).Ni^2 +
      (along d G w (T i)).No^2) L (𝓝 0)) :
    Tendsto (fun i => (along d G w (T i)).H) L (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := uniform_control hn hw ho
  have he := (h.const_mul C).sqrt
  rw [mul_zero,Real.sqrt_zero] at he
  refine squeeze_zero (fun i => (realized_boundary hn hw ho (T i)).1)
    (fun i => ?_) he
  exact Real.le_sqrt_of_sq_le (hc _)

/-- The differential equation is the remaining analytic step in this construction. -/
def Identity (A : ℝ → Trial) : Prop :=
  ∀ t, let b := A t
    HasDerivAt (fun u => (A u).H)
      ((-b.Ni ^ 2 - b.No ^ 2 - b.boundary +
        2 * (b.first + b.second + b.third + b.fourth)) / 2) t

theorem entropy_iff (hn : Near d) (hw : Speed w) (ho : Occurs d G) :
    Entropy (along d G w) ↔ Identity (along d G w) := by
  constructor
  · intro he t
    obtain ⟨_,_,_,_,_,hd,hi⟩ := he.2.1 t
    exact hd.hasDerivAt.congr_deriv (by linarith only [hi])
  intro hi
  refine ⟨H_uniform hn ho hw,fun t => ?_,fun t _ hh => ⟨id,strictMono_id,vanishing hn hw ho t hh⟩⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := realized_boundary hn hw ho t
  exact ⟨h₀,h₁,h₂,h₃,h₄,(hi t).differentiableAt,by rw [(hi t).deriv]; ring⟩

theorem entropy_of_identity (he : ∀ d : ℝ, Near d → ∀ w, Speed w →
    ∀ G, Occurs d G → Averaged w G → Identity (along d G w)) :
    EntropyGoal :=
  fun d hn w hw G ho ha => ⟨_,on_limit hn hw ho,(entropy_iff hn hw ho).mpr (he d hn w hw G ho ha)⟩

end TrialFlow

end PeriodicFronts

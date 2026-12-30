module
public import Solutions.LongExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exclusion of small scaled gaps and reduction to the remaining real parameters
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem no_peak (hg : gap d ≤ 1/10^89) : ¬Recur.Peak d w G :=
  fun hp => (compact hp).not_ge hg

theorem rigidity (hn : Near d) (hg : gap d ≤ 1/10^89)
    (hw : Speed w) (hf : Anchor d w f) : RigidLimit d w f :=
  (Recur.rigid_iff_no_peak hn hw hf).mpr fun _ => no_peak hg

theorem parameters (hp : Recur.Peak d w G) :
    gap d ∈ Ioc (1/10^89) (5/3) ∧
    (G 0).z sLow ∈ Ioo (1/10) (1-1/10^44) ∧
    distance ((G 0).z sLow) < (8/3:ℝ)^4 :=
  ⟨⟨compact hp,hp.near.2⟩,⟨ShortCrossing.crossing hp,by linarith only [length_bound hp]⟩,
    bounded hp⟩

theorem reduce_to_remaining
    (h : ∀ d w (G : ℝ → Shape), gap d ∈ Ioc (1/10^89) (5/3) →
      (G 0).z sLow ∈ Ioo (1/10) (1-1/10^44) →
      distance ((G 0).z sLow) < (8/3:ℝ)^4 → ¬Recur.Peak d w G) :
    Classification ∧ Stability :=
  Recur.reduce_to_peaks fun _ _ _ hp =>
    h _ _ _ (parameters hp).1 (parameters hp).2.1 (parameters hp).2.2 hp

end LongRange

end PeriodicFronts

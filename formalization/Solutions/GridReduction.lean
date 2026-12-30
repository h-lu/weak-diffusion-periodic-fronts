module
public import Solutions.GridCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rigidity for small gaps and the remaining compact region
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}
variable {S : Slab}

theorem no_peak (hg : gap d ≤ 1/16000000000) : ¬Recur.Peak d w G :=
  fun hp => (gap_lower hp).not_ge hg

theorem rigidity (hn : Near d) (hg : gap d ≤ 1/16000000000)
    (hw : Speed w) (hf : Anchor d w f) : RigidLimit d w f :=
  (Recur.rigid_iff_no_peak hn hw hf).mpr fun _ => no_peak hg

theorem parameters (hp : Recur.Peak d w G) :
    gap d ∈ Ioc (1/16000000000) (5/3) ∧
    (G 0).z sLow ∈ Ioo (1/10) (1-1/82000) ∧ distance ((G 0).z sLow) < 6 :=
  ⟨⟨gap_lower hp,hp.near.2⟩,⟨ShortCrossing.crossing hp,by linarith only [length_lower hp]⟩,
    bounded hp⟩

theorem reduce_to_remaining
    (h : ∀ d w (G : ℝ → Shape), gap d ∈ Ioc (1/16000000000) (5/3) →
      (G 0).z sLow ∈ Ioo (1/10) (1-1/82000) →
      distance ((G 0).z sLow) < 6 → ¬Recur.Peak d w G) :
    Classification ∧ Stability :=
  Recur.reduce_to_peaks fun _ _ _ hp =>
    h _ _ _ (parameters hp).1 (parameters hp).2.1 (parameters hp).2.2 hp

end Grid

end PeriodicFronts

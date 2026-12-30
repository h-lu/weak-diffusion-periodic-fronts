module
public import Solutions.GridDissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local exclusion from a bound for the displacement term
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
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}

def LocalTest.Applies (B : LocalTest) (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  ResponseLine.Scales d f w (val B.inner.projection) (val B.inner.actual) ∧
  B.edge.price.Bounds f (TrialFlow.project d f w) ∧
  B.edge.price.Bounds f (press f w (f.z sLow))

theorem LocalTest.exclude (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : B.Applies d (G 0) w) (hn : Grid.Norm S (val n)) (ha : Hit P a)
    (he : B.ok S n P = true)
    (hb : RationalResponse.Caps d (G 0) w (val B.inner.observation.rate)
      (val B.inner.observation.rate) →
      let b := TrialFlow.trial d (G 0) w
      b.third ≤ a*b.Ni*b.No) : False := by
  simp only [LocalTest.ok,Bool.and_eq_true] at he
  obtain ⟨⟨hi,hm⟩,hd⟩ := he
  have hf := hp.occurs.1 0
  have hz := (h.crossing hf).interval
  have he' := edge_checked hp h ho.2.1 ho.2.2 hm
  have hx := hi
  unfold Inner.ok at hx
  have hc := Observer.response hp hz (h.mass hp.near).1 h.reach.2
    (Bool.and_eq_true_iff.mp hx).1
  exact (dissipation h hp.near ha hd).not_ge
    (Inner.necessary hp hz (h.mass hp.near).1 h.reach.2 ho.1 he' hi (hn hp h) (hb hc.2))

end Grid

end PeriodicFronts

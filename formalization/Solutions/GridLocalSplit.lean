module
public import Solutions.GridLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The balanced and displaced branches of the local test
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

theorem LocalTest.balanced (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : B.Applies d (G 0) w) (hn : Grid.Norm S (val n))
    (he : B.ok S n 0 = true)
    (hj : TrialFlow.project d (G 0) w = center d (G 0) w) : False := by
  apply B.exclude hp h ho hn exact_zero he
  intro _
  obtain ⟨p,_,_,ht⟩ := CutCost.third_mean hp.near (hp.occurs.1 0) hp.speed
  simp only [ht,hj,sub_self,zero_mul,le_refl]

def LocalTest.chargedOK (B : LocalTest) (S : Frame) (n : ℕ) (K : Partition)
    (L U : Price) (slope : ℕ) : Bool :=
  K.ok S L &&
  B.ok S n (atGrid (K.value L U B.inner.observation.rate)*atGrid slope)

theorem LocalTest.displaced (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : B.Applies d (G 0) w) (hn : Grid.Norm S (val n))
    (hl : L.Bounds (G 0) (min (center d (G 0) w) (TrialFlow.project d (G 0) w)))
    (hu : U.Bounds (G 0) (max (center d (G 0) w) (TrialFlow.project d (G 0) w)))
    (he : B.chargedOK S n K L U i = true)
    (hj : |TrialFlow.project d (G 0) w-center d (G 0) w| ≤
      val i*(TrialFlow.trial d (G 0) w).No) : False := by
  obtain ⟨hk,hb⟩ := Bool.and_eq_true_iff.mp he
  exact B.exclude hp h ho hn ((grid _).mul (grid _)) hb
    fun hc => third_bound hp h hc hl hu hk hj

end Grid

end PeriodicFronts

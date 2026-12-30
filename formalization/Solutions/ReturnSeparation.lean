module
public import Solutions.CappedDiscrete
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform lower bound on time displacement from a transverse visit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

theorem state_period (hf : Flow ε η U) (hp : RegularPeriodic ε η Φ)
    (he : Φ (a+x) = Φ a) : Function.Periodic Φ x := by
  obtain ⟨T,ht,hh⟩ := hp.2
  let f := fun b => (Φ (a+x+b),Φ (a+b))
  have hv : Function.Periodic f T := by
    intro b
    unfold f
    rw [← add_assoc,← add_assoc,hh,hh]
  intro t
  obtain ⟨b,hb,heq⟩ := hv.exists_mem_Ico₀ ht (t-a)
  have ha : Φ (a+x+(t-a)) = Φ (a+x+b) := congrArg Prod.fst heq
  have hc : Φ (a+(t-a)) = Φ (a+b) := congrArg Prod.snd heq
  rw [show a+x+(t-a) = t+x by ring] at ha
  rw [add_sub_cancel] at hc
  rw [ha,hc,← hf.2.2.2.2 Φ hp.1 (a+x) b hb.1,he,hf.2.2.2.2 Φ hp.1 a b hb.1]

theorem time_separated (hf : Flow ε η U) (hp : RegularPeriodic ε η Φ)
    (ht : LeastPeriod Φ T) (hx : |x| ≤ T/2) (h : x ≠ 0) (a : ℝ) :
    Φ (a+x) ≠ Φ a := by
  intro he
  have hv := state_period hf hp he
  have hl : T ≤ |x| := by
    rcases h.lt_or_gt with hn|hn
    · rw [abs_of_neg hn]
      exact ht.2.2 _ (neg_pos.mpr hn) hv.neg
    rw [abs_of_pos hn]
    exact ht.2.2 _ hn hv
  linarith only [hx,hl,ht.1]

def chord (Φ : ℝ → X d) (a x : ℝ) :=
  |dslope (electric Φ) a (a+x)| + dist (Φ (a+x)) (Φ a)

theorem chord_cont (hp : RegularPeriodic ε η Φ) (a : ℝ) :
    Continuous (chord Φ a) := by
  have hh (t : ℝ) := (hp.1.2.2.1 t (mem_univ _)).differentiableAt
  have hc : Continuous (electric Φ) := (show Differentiable ℝ (electric Φ) from hh).continuous
  have he : Continuous (dslope (electric Φ) a) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr ⟨hc.continuousOn,hh a⟩)
  have ha : Continuous (fun x : ℝ => a+x) := continuous_const.add continuous_id'
  exact (he.comp ha).abs.add ((hp.continuous.comp ha).dist continuous_const)

end Attract

end PeriodicFronts

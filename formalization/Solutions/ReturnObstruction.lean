module
public import Solutions.ReturnRetract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The only finite history obstruction remaining after the flight estimates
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

def Obstruction (ν T : ℝ) (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (a : ℝ), 0 < a → ∃ c : Chain d, c.Legal ν T M a n U Φ

theorem Flight.obstruction (f : Flight ν T κ K ρ U Φ) (hf : Flow ε η U)
    {W : Window} (hp : FirstReturn W ε η Φ T) (hb : ¬OrbitBounds U Φ) :
    Obstruction ν T U Φ := by
  obtain ⟨L,hl,hr⟩ := f.rephase hf hp
  have hK := f.constant
  refine ⟨chainCost κ T K L,
    (exp_pos _).trans_le (chain_cost f.margin f.span hK hl).1,fun n a ha => ?_⟩
  obtain ⟨γ,hg,hg',hn⟩ := short_rate f.margin f.span n
  obtain ⟨C,hc,hc',hc''⟩ := large_cost hK ha n
  have hm := (mul_le_mul_of_nonneg_right hg' f.span.le).trans_lt
    (ceiling_margin f.margin f.span)
  obtain ⟨Y,θ,N,h⟩ :=
    f.first hf hp hl hr hc hg (lt_min f.radius (div_pos ha hK)) hm hb
  have hd := min_le_left ρ (a/K)
  have hs : K*min ρ (a/K) ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  exact ⟨_,h.retract_legal f (h.long f hd hn hc') hn hg' hd hl ha hc'' hs⟩

theorem Flight.bounds (f : Flight ν T κ K ρ U Φ) (hf : Flow ε η U)
    {W : Window} (hp : FirstReturn W ε η Φ T) (he : ¬Obstruction ν T U Φ) :
    OrbitBounds U Φ := by
  by_contra hb
  exact he (f.obstruction hf hp hb)

end Attract

end PeriodicFronts

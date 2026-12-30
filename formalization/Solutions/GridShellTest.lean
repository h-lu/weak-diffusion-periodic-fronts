module
public import Solutions.GridShellDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Validation of a shell lower bound including the cap constraint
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
variable {s₀ t₀ j₀ : ℕ}
variable {m₀ c₀ q₀ x₀ l₀ : ℕ}
variable {K : ShellTest}

def ShellTest.ok (K : ShellTest) (S : Frame) : Bool :=
  decide (0 < K.price) && S.scaledMassOK K.price && K.rateOK S && K.expOK S

theorem ShellTest.exp_le (he : K.expOK S = true) :
    0 < val K.density ∧ ShellBound.factor*val K.density*
      exp (val (K.quad S)*val K.tangent^2+val K.rate) ≤ 1 :=
  log_exp_ok (((grid (K.quad S)).mul (grid K.tangent).sq).add (grid K.rate)) he

theorem shell_test (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (he : K.ok S = true) :
    0 < val K.price ∧ 0 < val K.density ∧
    mass f w (val K.price/capLength d) (capLength d) ≤ gap d ∧
    ShellBound.Minorant f w (val K.price/capLength d) (capLength d)
      (val K.density) (val K.rate) := by
  simp only [ShellTest.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨hp,hc⟩,hr⟩,hx⟩ := he
  obtain ⟨hm,hm'⟩ := ShellTest.exp_le hx
  have hu := K.upper h
  rw [← ScaledTail.cap_price hn (val K.price)] at hu
  refine ⟨pos hp,hm,h.shell_mass hn hf hw hc,?_⟩
  exact ShellBound.minorant_of_exp hf hw (div_pos (pos hp) (cap_spec hn).1.1)
    (cap_mem hn) hu (nn (K.quad S)) (K.quad_le h) le_rfl (K.rate_le h hr) hm'

end Grid

end PeriodicFronts

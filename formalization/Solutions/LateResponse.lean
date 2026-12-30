module
public import Solutions.LateDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rational decay after incorporating the local variation into the trace
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Cubic ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}
variable {J : ℝ}

open RationalResponse
variable (hf : f.Valid d) (hw : Speed w)
include hf hw
variable (h : Family d f w c H H)
include h
theorem Family.response (hp : 0 < p) (hy : y ∈ levels) :
    let g := p*B y*Sweep.reach f
    |(TrialFlow.trial d f w).response p y| ≤
      (14/25*H)*RationalResponse.factor g g*(TrialFlow.trial d f w).Ni := by
  let v := velocity f w y p
  let g := p*B y*Sweep.reach f
  have hx := levels_open hy
  have hg : 0 < g := mul_pos (mul_pos hp (B_pos hx)) (reach_pos hf)
  have hv : 0 < v := velocity_pos hf hw hx hp
  have hm := weight_pos hf hw hv
  have hs := at_pressure hf hw hx hp
  obtain ⟨a,b,ha,h₁,h₂,h₃,h₄⟩ := h.limits
  have hi := Ni_nonneg d f w
  have he := double_abs hf hv h.cut h₁ h₂ h₃ h₄ h.positive.le hi ha hg.le
    (BackDecay.scale_lower hf hw hx hp) hs
  have hj := response_decompose (d := d) hf h.cut hp hy
  dsimp only at hj ⊢
  apply le_of_mul_le_mul_right _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,hj]
  unfold augmented at he
  dsimp only [g,v] at he
  rw [show ∀ A B C : ℝ, A-B+C=A+C-B from fun _ _ _ => by ring]
  exact he.trans_eq (by ring)

end LateTrace

end PeriodicFronts

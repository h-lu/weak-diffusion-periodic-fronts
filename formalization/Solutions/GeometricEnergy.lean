module
public import Solutions.GeometricTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalized loss controlled by exterior energy
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace GeometricLoss
open TrialFlow Stationary EndGap JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open LongRange PowerHardy
variable {e : ℝ}

theorem clear_fraction (hz : z ∈ levels) (hp : e < p)
    (hx : H*(fraction z e p t)^2 ≤ k*fraction z e p t - m^2)
    (he : k*((1+z)*e*(p-e))*(t/2) ≤
      (1-z)*m^2*(p-e)^2 + T/(1+z)*v^2) :
    H*(1+z)^3*e^2*t^2 ≤ 4*(1-z)*T*v^2 := by
  have hr := sub_pos.mpr hz.2
  have ha := add_pos_of_pos_of_nonneg one_pos hz.1
  have hq := fraction_eq (t := t) hz hp
  have ht := mul_le_mul_of_nonneg_left hx
    (mul_nonneg hr.le (sq_nonneg (p-e)))
  have hk : H*(1-z)*(p-e)^2*(fraction z e p t)^2 ≤ T/(1+z)*v^2 := by
    linarith only [ht,he,congrArg (· * (k*(p-e))) hq]
  have h₁ := mul_le_mul_of_nonneg_left hk (mul_pos hr ha).le
  have h₂ : (1+z)*(T/(1+z)) = T := mul_div_cancel₀ _ ha.ne'
  linarith only [h₁,congrArg (fun x => (1+z)*H*x^2) hq,
    congrArg (· * ((1-z)*v^2)) h₂]

theorem energy (h : Recur.Peak d w G)
    (hp : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hu : FitWidth d (G 0) (1/Ceiling.scaled d) (TrialFlow.project d (G 0) w) τ T u v)
    (hx : Test (TrialFlow.project d (G 0) w/(1/Ceiling.scaled d)) τ H
      (normalized d (G 0) w)) :
    let f := G 0
    H*(1+f.z sLow)^3*(1/Ceiling.scaled d)^2*lossAt d f w^2 ≤
      4*(1-f.z sLow)*T*(TrialFlow.trial d f w).No^2 := by
  have hf := h.occurs.1 0
  have hz := hf.level low_band
  have hy := CutCost.project_above hf h.speed hp (right_mem_Icc.mpr hz.1)
  obtain ⟨m,a,b,k,hk,he⟩ := hx
  exact clear_fraction hz (floor_project h) he
    (peak_test h ⟨le_rfl,hy⟩ le_rfl hu hk)

end GeometricLoss

end PeriodicFronts

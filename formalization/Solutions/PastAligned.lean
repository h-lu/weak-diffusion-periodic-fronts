module
public import Solutions.PastResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exponential decay modulo the time tangent with one uniform constant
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

def Aligned (d ε ν T s : ℝ) (E : ℝ → ℝ) (n : ST) (A : Vector) : Prop :=
  ∃ C > (0:ℝ), ∀ j : ℕ, ∃ b : ℝ, ∀ t : ℝ, j*T+t ∈ Icc 0 T →
    |A.e t - b*deriv E (s+t)| ≤ C ∧
    ∀ x : ℝ, |A.G t x - b*tangentG ε E n (s+t) x| ≤ C*exp (-(ν*|x-d|))

namespace Batch
variable {B : Batch d} {hε : 0 < ε} {hη : 0 < η}

theorem Legal.aligned (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (hc : RegularPeriodic ε η Φ)
    (c : ProfileControl ε ν H K Φ n) :
    Aligned d ε ν T B.center (electric Φ) n ((B.family T hε hη).linear Φ n) := by
  have hm := h.cost
  have hv := hf.constant
  have hb : 0 < budget M V := by unfold budget; positivity
  have hp := h.valid hf hc c
  refine ⟨V*M + 8 * budget M V,by positivity,fun j => ⟨B.lag T j,fun t ht => ?_⟩⟩
  constructor
  · have hl := hp.residual_field hε hη hc c.rep (h.shift_limit j) t
    refine (le_of_tendsto hl.abs ?_ : _ ≤ V*M).trans (le_add_of_nonneg_right (by positivity))
    filter_upwards [h.close_aligned hf ht] with i hi
    rw [abs_div,abs_of_pos (hp.pos i),div_le_iff₀ (hp.pos i)]
    exact (field_part _ _).trans hi
  intro x
  have hl := hp.residual_mass hε hη hc c.rep c.smooth (h.shift_limit j) t x
  let r := ν*|x-d|
  have hr := ((h.shrink.const_mul M).add_const (budget M V*exp (-r))).const_mul 8
  rw [mul_zero,zero_add,← mul_assoc] at hr
  refine (le_of_tendsto_of_tendsto hl.abs hr ?_).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (exp_pos _).le)
  filter_upwards [h.envelope hf ht] with i hi
  rw [abs_div,abs_of_pos (hp.pos i),div_le_iff₀ (hp.pos i),mul_assoc]
  exact (primitive_tail hf.pos.le _ _ _).trans
    (mul_le_mul_of_nonneg_left (hi r) (by norm_num))

end Batch

end PastFlow

end Attract

end PeriodicFronts

module
public import Solutions.StripApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The given reference belongs to the uniform family of stretched coefficients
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}


def ratio (Q : Positions) (t ξ : ℝ) := Twin.recSlope (Plan.slope Q t) (tanh ξ)

theorem ratio_identity (Q : Positions) (t ξ : ℝ) :
    stretchWeight ξ*ratio Q t ξ = inverseSlope Q t (tanh ξ) := by
  have hb := (B_pos (stretch_mem ξ)).ne'
  rw [ratio,Twin.recSlope,stretchWeight,mul_inv_rev,← mul_assoc,mul_comm (B _),mul_assoc,
    mul_inv_cancel₀ hb,mul_one,inverseSlope,one_div]

theorem Reference.pressure_index (h : Reference D₀ W k K ε η) (t : ℝ) :
    ∃ i : Stretched.Index k K, ratio D₀.P.Q t = Stretched.pressureFamily i := by
  obtain ⟨n,hn,hq,_⟩ := h.profile
  obtain ⟨T,hp⟩ := h.first
  let Q := quantile d n
  have hv (u : ℝ) : View d k K (centered Q u) (sensor D₀.P.Y u)
      (shift Q u) (D₀.P.z u) := by
    rw [show Q = D₀.P.Q from hq.symm]
    exact h.read₁ u
  let j : Stretched k K :=
    ⟨rescaled ε Q,fun r => shift Q (r/ε),fun r => inverseSlope Q (r/ε) 0,
      hn.rescaled_smooth hp.1.1.1 h.visc h.relax,
      fun r => by
        rw [abs_of_nonneg (hv _).data.radius.1]
        exact (hv _).data.radius.2,
      fun r => by
        have hu := view_pressure (hv (r/ε)) (levels_open zero_level)
        rw [show B 0 = 1 by norm_num [B]] at hu
        rw [abs_of_pos ((one_div_pos.mpr h.big).trans_le hu.1)]
        exact hu.2,
      fun r x => by
        dsimp only [Q]
        rw [hn.rescaled_value]
        exact Twin.Coupling.slope_mem (hv _) (stretch_mem x),
      hn.rescaled_time hp.1.1.1 h.visc h.relax⟩
  refine ⟨(j,ε*t),?_⟩
  ext x
  rw [hq]
  change _ = (rescaled ε (quantile d n) (ε*t) x + stretchWeight x *
    shift (quantile d n) (ε*t/ε))⁻¹
  rw [hn.rescaled_value,mul_div_cancel_left₀ _ h.visc.ne']
  rfl

theorem Reference.ratio_range (h : Reference D₀ W k K ε η) (t ξ : ℝ) :
    ratio D₀.P.Q t ξ ∈ Icc K⁻¹ k⁻¹ := by
  have hh := Twin.Coupling.slope_mem (h.read₁ t) (stretch_mem ξ)
  exact ⟨inv_anti₀ (h.pos.trans_le hh.1) hh.2,inv_anti₀ h.pos hh.1⟩


end PastFlow

end Attract

end PeriodicFronts

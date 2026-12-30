module
public import Solutions.ZoomSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform estimates at a physical time using a past interval of length V divided by viscosity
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

namespace Zoom
open Interior
variable {ξ α β : ℝ} {p₁ p₂ : ℝ → ℝ} {D₁ : ℕ → ℝ}


def Tested (α ε L : ℝ) (Q : Positions) (n : ST) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  UnitBound α n t ∧ (∃ v, HasDerivWithinAt f v (Iic t) t) ∧ Motion ε L Q n t

def Eligible (α : ℝ) (n : ST) (f : ℝ → ℝ) : Prop :=
  Blend (fun t => warp α (n t)) f ∧ Continuous f

theorem estimates (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) (hα : α ≤ 1) (N : ℕ) :
    ∃ V C : ℝ, 0 < V ∧ 0 < C ∧
    ∀ {d ε η : ℝ} {W : Window} {H : Twin.Coupling d}, Reference H W k K ε η →
      ∀ {n : ST} {f : ℝ → ℝ}, Eligible α n f →
      ∀ t, (∀ u ∈ Icc (t-V/ε) t, Tested α ε L H.P.Q n f u) →
      ∀ ξ, |iteratedDeriv N (warp α (n t)) ξ| ≤ C := by
  obtain ⟨D,hu⟩ := uniform hk hK hL hα
  obtain ⟨V,C,hV,hC,he⟩ := apply_terminal
    (show (0:ℝ) < K⁻¹*K⁻¹ by positivity) D N
  refine ⟨V,C,hV,hC,?_⟩
  intro d ε η W H h n f hh t ht ξ
  have hε := h.visc
  have hs : ∀ r ∈ Icc (ε*t-V) (ε*t), (∀ x, |slow α ε n r x| ≤ 1) ∧
      (∃ v, HasDerivWithinAt (fun u => f (u/ε)) v (Iic r) r) ∧
        Point (K⁻¹*K⁻¹) D (slow α ε n) r := by
    intro r hr
    have hr' : r/ε ∈ Icc (t-V/ε) t := by
      rw [mem_Icc,le_div_iff₀ hε,div_le_iff₀ hε,sub_mul,div_mul_cancel₀ _ hε.ne']
      exact ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    obtain ⟨hn,⟨v,hv⟩,hm⟩ := ht _ hr'
    exact ⟨hn.warp_le,⟨_,slow_deriv hε hv⟩,hm.point h hu⟩
  have hb := he (slow α ε n) (fun u => f (u/ε)) (hh.1.slow ε)
    (hh.2.comp (continuous_id.div_const _)) (ε*t) hs ξ
  rwa [slow,mul_div_cancel_left₀ _ hε.ne'] at hb

theorem warp_smooth (hp : P.Regular) (α : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => warp α (P.G t))) := by
  have hw := (Mix.power_smooth α).comp_contDiff stretch_smooth stretch_mem
  have hu : ContDiff ℝ ∞ (fun z : ℝ × ℝ => P.G z.1 (tanh z.2)) :=
    contDiff_iff_contDiffAt.mpr fun z => (hp.mass z.1 (stretch_mem z.2)).comp z
      (g := Function.uncurry P.G) (f := fun u : ℝ × ℝ => (u.1,tanh u.2))
      (contDiff_fst.prodMk (stretch_smooth.comp contDiff_snd)).contDiffAt
  exact (hw.comp contDiff_snd).mul hu


end Zoom

end PastFlow

end Attract

end PeriodicFronts

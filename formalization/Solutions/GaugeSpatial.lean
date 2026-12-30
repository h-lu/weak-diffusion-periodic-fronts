module
public import Solutions.GaugeWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial estimates of all orders uniform up to the terminal arrival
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

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

namespace Sample
variable {A₀ : Sample d}


def Spatial (k K L : ℝ) (N : ℕ) (C : ℝ) : Prop :=
  ∀ {d : ℝ} {A : Sample d} {W : Window} {M : ℝ}, A.Estimated W k K L M → 0 < M →
    ∀ t ≤ A.cutoff, ∀ ξ, |iteratedDeriv N (Zoom.warp weight (A.shape t)) ξ| ≤ C*M

theorem spatial (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Spatial k K L N C := by
  obtain ⟨V,C,_,hC,hh⟩ := Zoom.estimates hk hK (scaledC_pos hk hK hL) weight_mem.2.le N
  have hl := tailC_pos hk hK hL
  refine ⟨tailC k K L*C,mul_pos hl hC,?_⟩
  intro d A W M h hm t ht ξ
  let b := tailC k K L*M
  have hb : 0 < b := mul_pos hl hm
  have hx := hh h.toReference (h.eligible b⁻¹ weight) t
    (fun _ hu => h.tested hm (hu.2.trans ht)) ξ
  have he : Zoom.warp weight (fun x => b⁻¹*A.shape t x) =
      (fun x => b⁻¹*Zoom.warp weight (A.shape t) x) := by
    ext x
    unfold Zoom.warp
    ring
  rw [he,iteratedDeriv_const_mul_field,abs_mul,abs_of_pos (inv_pos.mpr hb),
    inv_mul_le_iff₀ hb] at hx
  exact hx.trans_eq (by unfold b; ring)

def Three (g : ℝ → ℝ) (C : ℝ) :=
  ∀ ξ, |g ξ| ≤ C ∧ |deriv g ξ| ≤ C ∧ |deriv (deriv g) ξ| ≤ C

theorem first_three (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ} {A : Sample d} {W : Window} {M : ℝ},
      A.Estimated W k K L M → 0 < M → ∀ t ≤ A.cutoff, Three (Zoom.warp weight (A.shape t)) (C*M) := by
  obtain ⟨a,ha,h₀⟩ := spatial hk hK hL 0
  obtain ⟨b,hb,h₁⟩ := spatial hk hK hL 1
  obtain ⟨c,hc,h₂⟩ := spatial hk hK hL 2
  refine ⟨a+b+c,by positivity,?_⟩
  intro d A W M h hm t ht ξ
  have hu := h₀ h hm t ht ξ
  have hv := h₁ h hm t ht ξ
  have hw := h₂ h hm t ht ξ
  rw [iteratedDeriv_zero] at hu
  rw [iteratedDeriv_one] at hv
  rw [iteratedDeriv_succ,iteratedDeriv_one] at hw
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le),
    hv.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le),
    hw.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le)⟩


end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts

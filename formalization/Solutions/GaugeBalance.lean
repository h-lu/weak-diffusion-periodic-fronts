module
public import Solutions.GaugeLeg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The balance of field and clock perturbations at landing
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

namespace LinearLeg
variable {X Z V R : ℝ → ℝ} {i N : ℝ} (h : LinearLeg m C M η ρ I a b c X Z V R)
include h


def base (I : Arc) (Z : ℝ → ℝ) (M : ℝ) := |Z I.start|+M
def full (I : Arc) (Z : ℝ → ℝ) (a M : ℝ) := |Z I.start|+|Z a|+M

theorem base_nn : 0 ≤ base I Z M := add_nonneg (abs_nonneg _) h.error_nn
theorem err_le : M ≤ base I Z M := le_add_of_nonneg_left (abs_nonneg _)
theorem full_nn : 0 ≤ full I Z a M :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) h.error_nn

theorem exit_le : |Z a| ≤ full I Z a M :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right h.error_nn)

theorem z_early (ht : t ∈ Icc I.start a) : |Z t|+M ≤ full I Z a M := by
  rw [h.affine ht]
  exact add_le_add (interpolation_bound h.path.toIncoming ht
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))) le_rfl

theorem z_tilt (ht : t ∈ Icc I.start a) (hi : |i| = 1) (he : i*Z a = |Z a|) :
    |Z a|-2*(1-I.phase a t)*full I Z a M ≤ i*Z t := by
  have hh := h.path.phase_range ht
  have hu : |i*Z I.start| = |Z I.start| := by rw [abs_mul,hi,one_mul]
  have hl : -(2*full I Z a M) ≤ i*Z I.start-|Z a| := by
    unfold full
    linarith only [hu,neg_le_abs (i*Z I.start),h.error_nn,abs_nonneg (Z I.start),abs_nonneg (Z a)]
  rw [h.affine ht,interpolate]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hh.2),
    congrArg (fun x => I.phase a t*x) he]

theorem balance (ht : t ∈ Ioc I.start a) : Balance m C (full I Z a M) (X t) (R t) := by
  have hj := Ioc_subset_Icc_self ht
  have hv := h.path.speed hj
  have hp := h.path.pos
  have hL := h.path.rise
  obtain ⟨L,hl,hh⟩ := h.driver t (Icc_subset_Icc_right h.path.time.2.le hj)
  refine ⟨I.rise a*I.v t,I.rise a*L,
    hv.trans (le_mul_of_one_le_left (hp.le.trans hv) hL.1),
    ⟨hl.1.trans (le_mul_of_one_le_left (hp.le.trans hl.1) hL.1),
      by linarith only [mul_le_mul hL.2 hl.2 (hp.le.trans hl.1) (by norm_num)]⟩,?_⟩
  let E := V t+L*X t
  have he : |E| ≤ C*full I Z a M :=
    hh.trans (mul_le_mul_of_nonneg_left (h.z_early hj) h.const_pos.le)
  have hd : |Z a-Z I.start| ≤ full I Z a M := by
    rw [abs_sub_comm]
    exact (abs_sub _ _).trans (le_add_of_nonneg_right h.error_nn)
  have heq : I.rise a*I.v t*R t-I.rise a*L*X t =
      (Z a-Z I.start)*I.v t-I.rise a*E := by
    have hu := h.early ht
    rw [div_mul_eq_mul_div,eq_div_iff h.path.rise_pos.ne'] at hu
    unfold E
    linarith only [hu]
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos h.path.rise_pos,loss]
  have h₁ := mul_le_mul hd (h.path.boundedV t) (abs_nonneg _) h.full_nn
  have h₂ := mul_le_mul hL.2 he (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂]


end LinearLeg

end Gauge

end PastFlow

end Attract

end PeriodicFronts

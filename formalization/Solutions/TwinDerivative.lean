module
public import Solutions.TwinPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Derivative testing on closed spatial intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

theorem compact_integral {G : ℕ → ℝ → ℝ} (ha : a ≤ b)
    (hc : ∀ i, ContinuousOn (G i) (Icc a b))
    (hg : ContinuousLimit (Icc a b) G f) :
    Tendsto (fun i => ∫ x in Icc a b, G i x) atTop (𝓝 (∫ x in Icc a b, f x)) := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
  · rw [uIcc_of_le ha]
    exact Eventually.of_forall hc
  rw [uIcc_of_le ha]
  exact hg.compact Subset.rfl isCompact_Icc

theorem derivative_polynomial {G J : ℕ → ℝ → ℝ} (ha : a ≤ b)
    (hc : ∀ i, ContinuousOn (J i) (Icc a b))
    (hd : ∀ i x, x ∈ Icc a b → HasDerivAt (G i) (J i x) x)
    (hg : ContinuousLimit (Icc a b) G (fun _ => 0)) (P : Polynomial ℝ) :
    Tendsto (fun i => ∫ x in Icc a b, P.eval x * J i x) atTop (𝓝 0) := by
  have hk (i : ℕ) : ContinuousOn (G i) (Icc a b) :=
    fun _ hx => (hd i _ hx).continuousAt.continuousWithinAt
  have hi (i : ℕ) : (∫ x in Icc a b, P.eval x * J i x) =
      P.eval b * G i b - P.eval a * G i a -
        ∫ x in Icc a b, P.derivative.eval x * G i x := by
    simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun x => P.eval x) (v := G i)
    · exact (poly_cont P).continuousOn
    · rw [uIcc_of_le ha]
      exact hk i
    · exact fun x _ => P.hasDerivAt x
    · rw [min_eq_left ha,max_eq_right ha]
      exact fun _ hx => hd i _ (Ioo_subset_Icc_self hx)
    · exact (poly_cont P.derivative).intervalIntegrable _ _
    · exact (hc i).intervalIntegrable_of_Icc ha
  have ht := compact_integral (f := fun _ => 0)
    (G := fun i x => P.derivative.eval x * G i x) ha
    (fun i => (poly_cont P.derivative).continuousOn.mul (hk i)) (fun x hx => by
      have hv := (((poly_cont P.derivative).tendsto x).comp tendsto_snd).mul (hg _ hx)
      rw [mul_zero] at hv
      exact hv)
  have hv := (((hg.point (right_mem_Icc.mpr ha)).const_mul (P.eval b)).sub
    ((hg.point (left_mem_Icc.mpr ha)).const_mul (P.eval a))).sub ht
  simp only [mul_zero,sub_zero,integral_zero] at hv
  exact hv.congr fun i => (hi i).symm

theorem derivative_test {G J : ℕ → ℝ → ℝ} (ha : a ≤ b)
    (hc : ∀ i, ContinuousOn (J i) (Icc a b))
    (hb : ∀ i x, x ∈ Icc a b → |J i x| ≤ M)
    (hd : ∀ i x, x ∈ Icc a b → HasDerivAt (G i) (J i x) x)
    (hg : ContinuousLimit (Icc a b) G (fun _ => 0)) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun i => ∫ x in Icc a b, f x * J i x) atTop (𝓝 0) := by
  apply polynomial_extension (J := fun i p => ∫ x in Icc a b, p x * J i x)
    (M := M*(b-a)) hf _ (derivative_polynomial ha hc hd hg)
  intro i P δ hδ hP
  have h₁ : IntegrableOn (fun x => f x * J i x) (Icc a b) := (hf.mul (hc i)).integrableOn_compact (μ := volume) isCompact_Icc
  have h₂ : IntegrableOn (fun x => P.eval x * J i x) (Icc a b) := ((poly_cont P).continuousOn.mul (hc i)).integrableOn_compact (μ := volume) isCompact_Icc
  rw [← integral_sub h₁ h₂,← mul_assoc]
  apply Coupling.segment_bound ha
  intro x hx
  rw [← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_mul (hP _ hx).le (hb i _ hx) (abs_nonneg _) hδ.le

end Twin

end PeriodicFronts

module
public import Solutions.TwinCut
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform approximation of continuous tests in a family of bounded integrals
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

theorem polynomial_extension {J : ℕ → (ℝ → ℝ) → ℝ} (hc : ContinuousOn f (Icc a b))
    (hl : ∀ i (P : Polynomial ℝ) (δ : ℝ), 0 < δ →
      (∀ x ∈ Icc a b, |P.eval x-f x| < δ) →
        |J i f-J i (fun x => P.eval x)| ≤ δ*M)
    (ht : ∀ P : Polynomial ℝ, Tendsto (fun i => J i (fun x => P.eval x)) atTop (𝓝 0)) :
    Tendsto (fun i => J i f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hm : Tendsto (fun x : ℝ => x*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const M)
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨δ,hd,hu⟩ := (hn.and (hm.eventually_lt_const (half_pos he))).exists
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn _ _ _ hc δ hd
  filter_upwards [Metric.tendsto_nhds.mp (ht P) _ (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero] at hi ⊢
  have h := abs_add_le (J i f-J i (fun x => P.eval x)) (J i (fun x => P.eval x))
  rw [sub_add_cancel] at h
  linarith only [hi,hu,h,hl i P δ hd hP]

theorem poly_cont (P : Polynomial ℝ) : Continuous (fun x => P.eval x) :=
  continuous_iff_continuousAt.mpr (fun x => (P.hasDerivAt x).continuousAt)

end Twin

end PeriodicFronts

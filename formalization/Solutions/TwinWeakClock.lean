module
public import Solutions.TwinTestDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The integrated derivative vanishes against continuous functions of the observation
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

theorem Coupling.Good.read_error (h₀ : H.Good W V k K ε η) (ha : 0 < H.amp)
    (hl : l ≤ r) (hu : r-l ≤ C) (hg : ContinuousOn g (Icc (-14) 14))
    (P : Polynomial ℝ) (hd : 0 < δ) (hp : ∀ x ∈ Icc (-14) 14, |P.eval x-g x| < δ) :
    |H.readTest l r g-H.readTest l r (fun x => P.eval x)| ≤ δ*(derivC k K*C) := by
  have hn : 0 ≤ derivC k K := (abs_nonneg _).trans (h₀.nD_bound ha 0)
  rw [readTest,readTest,← integral_sub (h₀.weight_int ha hg l r)
    (h₀.weight_int ha (poly_cont P).continuousOn l r),← mul_assoc]
  refine le_trans (Coupling.segment_bound hl ?_)
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hd.le hn))
  intro t _
  rw [← mul_sub,abs_mul,mul_comm,abs_sub_comm]
  exact mul_le_mul (hp _ (h₀.observed_mem t)).le (h₀.nD_bound ha t) (abs_nonneg _) hd.le

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem small_against (hg : Continuous g) (T : ℕ → ℝ) :
    Tendsto (fun i => (A.H i).ns (T i) * (A.H i).weightAt g (T i)) atTop (𝓝 0) := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-14:ℝ) 14).Nonempty from ⟨0,by norm_num⟩) hg.abs.continuousOn
  have hh := small_mul_bounded (v := fun i => (A.H i).weightAt g (T i))
    (h₀.sensor_zero T) (C := |g z|) (Eventually.of_forall
      fun i => hz ((h₀.good i).observed_mem (T i)))
  exact hh.congr fun _ => mul_comm _ _

theorem polynomial_read (hl : ∀ i, T i ≤ U i) (hu : ∀ i, U i-T i ≤ C) (P : Polynomial ℝ) :
    Tendsto (fun i => (A.H i).readTest (T i) (U i) (fun x => P.eval x)) atTop (𝓝 0) := by
  let J := fun i => (A.H i).errorTerm (fun x => P.derivative.eval x)
  have he (S : ℕ → ℝ) : Tendsto (fun i => J i (S i)) atTop (𝓝 0) := by
    have ht := small_mul_bounded (v := fun i => (A.H i).vel₁ (S i))
      (h₀.small_against (poly_cont P.derivative) S)
      (Eventually.of_forall fun i => (h₀.good i).vel₁_bound (S i))
    refine ht.congr fun i => ?_
    unfold J errorTerm
    ring
  have hh := ((h₀.small_against (poly_cont P) U).sub
    (h₀.small_against (poly_cont P) T)).sub (integral_short (J := J) hl hu (fun S _ => he S))
  rw [sub_zero,sub_zero] at hh
  exact hh.congr fun i => (eq_sub_of_add_eq
    ((h₀.good i).read_parts (h₀.pos i) (hl i) P)).symm

theorem clock_test (hl : ∀ i, T i ≤ U i) (hu : ∀ i, U i-T i ≤ C)
    (hg : ContinuousOn g (Icc (-14) 14)) :
    Tendsto (fun i => (A.H i).readTest (T i) (U i) g) atTop (𝓝 0) :=
  polynomial_extension (J := fun i => (A.H i).readTest (T i) (U i)) hg
    (fun i P _ hd hp => (h₀.good i).read_error (h₀.pos i) (hl i) (hu i) hg P hd hp)
    (h₀.polynomial_read hl hu)

end Family.Valid

end Twin

end PeriodicFronts

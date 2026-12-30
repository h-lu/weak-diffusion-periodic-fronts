module
public import Solutions.TwinWeakClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Leg integration for integrable tests at moving interior times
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

def insideTime (T U : ℕ → ℝ) (y : ℝ) (i : ℕ) := legTimeAt (T i) (U i) y

theorem leg_rescaled (ha : a < b) (hi : IntegrableOn g (Icc a b)) :
    IntegrableOn (fun y => g (legTimeAt a b y)) (Ioo (0:ℝ) 1) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr hi
  have hu := (h.comp_add_left a).comp_mul_left (c := b-a)
  rw [sub_self,zero_div,div_self (sub_pos.mpr ha).ne'] at hu
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hu).mono_set
    Ioo_subset_Icc_self

theorem leg_zero {J : ℕ → ℝ → ℝ} (hw : ∀ i, U i-T i ∈ Icc W.short W.long)
    (hi : ∀ i, IntegrableOn (J i) (Icc (T i) (U i)))
    (hb : ∀ i t, |J i t| ≤ C)
    (ht : ∀ y ∈ Ioo (0:ℝ) 1, Tendsto (fun i => J i (insideTime T U y i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in Icc (T i) (U i), J i t) atTop (𝓝 0) := by
  have ha (i : ℕ) := sub_pos.mp (W.pos.trans_le (hw i).1)
  have hl := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := fun i y => J i (insideTime T U y i))
    (f := fun _ => 0) (fun _ => C)
    (fun i => (leg_rescaled (ha i) (hi i)).aestronglyMeasurable)
    (integrableOn_const measure_Ioo_lt_top.ne)
    (fun i => Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb i _)
    ((ae_restrict_mem measurableSet_Ioo).mono ht)
  rw [integral_zero] at hl
  have hc (i : ℕ) : |U i-T i| ≤ W.long := by
    rw [abs_of_pos (sub_pos.mpr (ha i))]
    exact (hw i).2
  refine (small_mul_bounded hl (Eventually.of_forall hc)).congr fun i => ?_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (ha i).le,leg_integral]
  rfl

end Twin

end PeriodicFronts

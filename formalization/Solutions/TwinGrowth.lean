module
public import Solutions.TwinFrozen
public import Solutions.PastRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An integrable bound for products of traces and rates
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

open Green

structure Growth (f : ℝ → ℝ) (C : ℝ) : Prop where
  cont : ContinuousOn f levels
  bound : ∀ x ∈ levels, |f x| ≤ C*Green.size x

namespace Growth

theorem nonneg (hf : Growth f C) : 0 ≤ C := by
  have hh := (abs_nonneg _).trans (hf.bound 0 zero_level)
  rwa [Coupling.size_zero,mul_one] at hh

theorem of_bound (hc : ContinuousOn f levels) (hb : ∀ x ∈ levels, |f x| ≤ C) :
    Growth f C := by
  have hp := (abs_nonneg _).trans (hb 0 zero_level)
  exact ⟨hc,fun x hx => (hb x hx).trans (le_mul_of_one_le_right hp (size_one hx))⟩

theorem const (c : ℝ) : Growth (fun _ => c) |c| :=
  of_bound continuousOn_const fun _ _ => le_rfl

theorem sub (hf : Growth f C) (hg : Growth g D) :
    Growth (fun x => f x-g x) (C+D) :=
  ⟨hf.cont.sub hg.cont,fun x hx => (abs_sub _ _).trans (by
    rw [add_mul]; exact add_le_add (hf.bound _ hx) (hg.bound _ hx))⟩

theorem add (hf : Growth f C) (hg : Growth g D) :
    Growth (fun x => f x+g x) (C+D) :=
  ⟨hf.cont.add hg.cont,fun x hx => (abs_add_le _ _).trans (by
    rw [add_mul]; exact add_le_add (hf.bound _ hx) (hg.bound _ hx))⟩

theorem scale (hf : Growth f C) (hc : ContinuousOn g levels)
    (hb : ∀ x ∈ levels, |g x| ≤ D) :
    Growth (fun x => g x*f x) (D*C) := by
  refine ⟨hc.mul hf.cont,fun x hx => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (hb x hx) (hf.bound x hx) (abs_nonneg _)
    ((abs_nonneg _).trans (hb _ hx))

theorem product (hf : Growth f C) (hg : Growth g D) (hx : x ∈ levels) :
    |f x*g x| ≤ C*D*Green.size x^2 := by
  rw [abs_mul,sq,mul_mul_mul_comm C D]
  exact mul_le_mul (hf.bound _ hx) (hg.bound _ hx) (abs_nonneg _)
    (mul_nonneg hf.nonneg (size_pos hx).le)

theorem pair_int (hf : Growth f C) (hg : Growth g D) :
    IntegrableOn (fun x => f x*g x) levels :=
  integrable_by_square (hf.cont.mul hg.cont) fun _ hx => hf.product hg hx

theorem int (hf : Growth f C) : IntegrableOn f levels := by
  simpa only [mul_one] using hf.pair_int (const 1)

theorem limit {F : ℕ → ℝ → ℝ} (hb : ∀ i, Growth (F i) C)
    (hh : ContinuousLimit levels F f) : Growth f C :=
  ⟨hh.continuousOn,fun x hx => le_of_tendsto (hh.point hx).abs
    (Eventually.of_forall fun i => (hb i).bound x hx)⟩

end Growth

theorem dominated {F : ℕ → ℝ → ℝ} (hc : ∀ i, ContinuousOn (F i) levels)
    (hb : ∀ i x, x ∈ levels → |F i x| ≤ C*Green.size x^2)
    (hl : ∀ x ∈ levels, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫ x in levels, F i x) atTop (𝓝 (∫ x in levels, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => C*Green.size x^2)
    (fun i => (hc i).aestronglyMeasurable measurableSet_Ico) (size_sq_integrable.const_mul C)
    (fun i => ?_) (LevelTransition.ae_level.mono hl)
  filter_upwards [LevelTransition.ae_level] with x hx
  rw [Real.norm_eq_abs]
  exact hb i x hx

theorem Coupling.Good.growth {H : Coupling d} (h₀ : H.Good W V k K ε η)
    (ha : 0 < H.amp) (t : ℝ) : Growth (H.height t) 22 := by
  have hh := h₀.green ha t
  refine ⟨hh.regular.cont,fun _ hx => ?_⟩
  simpa only [show (11:ℝ)*2=22 by norm_num] using hh.height hx

end Twin

end PeriodicFronts

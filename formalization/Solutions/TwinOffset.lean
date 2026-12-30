module
public import Solutions.TwinTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Identification of the trace after bounded positive time offsets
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

def Offset (T U : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ i in atTop, T i ≤ U i ∧ U i-T i ≤ C

theorem Offset.along (h : Offset T U C) (hσ : StrictMono σ) :
    Offset (T ∘ σ) (U ∘ σ) C := hσ.tendsto_atTop.eventually h

theorem Offset.self (T : ℕ → ℝ) : Offset T T 0 :=
  Eventually.of_forall fun i => ⟨le_rfl,le_of_eq (sub_self _)⟩

theorem profile_inj (hf : ContinuousOn f openLevels) (hg : ContinuousOn g openLevels)
    (hz : f 0 = g 0) (he : EqOn (profile f) (profile g) levels) : EqOn f g levels := by
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · rwa [← h]
  have h₁ := levels_open hx
  have hu := (profile_deriv hf h₁).unique
    ((profile_deriv hg h₁).congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem
      (show x ∈ Ioo (0:ℝ) 1 from ⟨h,hx.2⟩)).mono fun _ ht => he ⟨ht.1.le,ht.2⟩))
  rw [he hx,div_left_inj' (B_pos h₁).ne'] at hu
  linarith only [hu]

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem offset_height (hh : Trace A T f) (hu : Offset T U C) (hx : x ∈ levels) :
    Tendsto (fun i => (A.H i).height (U i) x) atTop (𝓝 (profile f x)) := by
  have hs := h₀.approach.2.1.mul_const (2*pushC k K*Green.size x*C)
  rw [zero_mul] at hs
  have hz : Tendsto (fun i => (A.H i).height (U i) x-(A.H i).height (T i) x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hs
    filter_upwards [hu] with i hi
    apply ((h₀.good i).increment (h₀.pos i) hi.1 hx).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi.2
      (mul_nonneg (mul_nonneg (by norm_num) (pushC_pos (h₀.good i).pos (h₀.good i).big).le)
        (zero_le_one.trans (Green.size_one hx)))) (h₀.good i).visc.le
  simpa only [zero_add,sub_add_cancel] using hz.add (hh.height.point (levels_open hx))

theorem offset_eq (hh : Trace A T f) (hu : Offset T U C) (hv : Trace A U g) :
    EqOn f g levels ∧ EqOn (profile f) (profile g) levels := by
  have he : EqOn (profile f) (profile g) levels := fun x hx =>
    tendsto_nhds_unique (h₀.offset_height hh hu hx) (hv.height.point (levels_open hx))
  exact ⟨profile_inj hh.cont hv.cont (hh.zero.trans hv.zero.symm) he,he⟩

end Family.Valid

end Twin

end PeriodicFronts

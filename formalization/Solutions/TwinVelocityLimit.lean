module
public import Solutions.TwinVelocityBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Limits of the two speed terms on interior observation samples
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

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem nV_limit (hs : Station d F) (hh : Trace A T f) (hu : Offset T U C)
    (hv : s ∈ band) (ht : Tendsto (A.sensed U) atTop (𝓝 s))
    (he : Tendsto (fun i => electric (A.H i).P.Y (U i)) atTop (𝓝 e))
    (hx : Tendsto (fun i => (A.H i).nE (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => (A.H i).nV (U i)) atTop (𝓝 (geomDiff F f s * PeriodicFronts.F e)) := by
  have h₁ := (h₀.geometry_limit hs hh hu hv ht).mul (he.const_mul 7)
  have h₂ := ((B_cont.tendsto _).comp (h₀.z₂_limit hs hv ht)).mul (hx.const_mul 7)
  have ha := h₀.approach.2.1.const_mul 2
  rw [mul_zero] at ha
  have h₃ := small_mul_bounded (v := fun i => (A.H i).gapP (U i)) ha
    (Eventually.of_forall fun i => (h₀.good i).gapP_bound (h₀.pos i) _)
  have h₄ := (h₁.add h₂).add h₃
  simp only [mul_zero,add_zero] at h₄
  exact h₄.congr fun i => ((h₀.good i).nV_eq _).symm

theorem secondary_field (he : Tendsto (fun i => electric (A.H i).P.Y (U i)) atTop (𝓝 e))
    (hx : Tendsto (fun i => (A.H i).nE (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => electric (A.H i).Q.Y ((A.H i).f (U i))) atTop (𝓝 e) := by
  have ht := (small_mul_bounded (v := fun i => (A.H i).amp) hx
    (Eventually.of_forall h₀.amp_bound)).add he
  rw [zero_add] at ht
  refine ht.congr fun i => ?_
  rw [nE,mul_div_cancel₀ _ (h₀.pos i).ne',dE,sub_add_cancel]

theorem vel₂_limit (hs : Station d F) (hv : s ∈ band) (ht : Tendsto (A.sensed U) atTop (𝓝 s))
    (he : Tendsto (fun i => electric (A.H i).P.Y (U i)) atTop (𝓝 e))
    (hx : Tendsto (fun i => (A.H i).nE (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => (A.H i).vel₂ (U i)) atTop
      (𝓝 (B (F.z s)*PeriodicFronts.F e)) := by
  have h₁ := ((B_cont.tendsto _).comp (h₀.z₂_limit hs hv ht)).mul
    ((h₀.secondary_field he hx).const_mul 7)
  have ha := h₀.approach.2.1.const_mul 2
  rw [mul_zero] at ha
  let I := fun i => inverseSlope (A.H i).Q.Q ((A.H i).f (U i)) ((A.H i).Q.z ((A.H i).f (U i)))
  have hi (i : ℕ) : |I i| ≤ 1/k := by
    have hp := ((h₀.good i).frame₂ 0).inv_bound ((A.H i).f (U i))
    exact (abs_of_nonneg hp.1).le.trans hp.2
  have h₂ := small_mul_bounded ha (Eventually.of_forall hi)
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine h₃.congr fun i => ?_
  rw [(h₀.good i).vel₂_eq,mul_comm (I i)]
  rfl

end Family.Valid

end Twin

end PeriodicFronts

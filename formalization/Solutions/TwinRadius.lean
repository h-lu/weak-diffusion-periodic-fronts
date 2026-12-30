module
public import Solutions.TwinSecond
public import Solutions.MovingGenerator
public import Solutions.MovingCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalized radius variations and a finite secant for the crossing displacement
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

theorem Family.Valid.radius_limit (h₀ : A.Valid W V k K) (hs : Station d F)
    (hh : Trace A T f) (hu : Offset T U C) (hv : s ∈ band)
    (ht : Tendsto (A.sensed U) atTop (𝓝 s)) :
    Tendsto (fun i => (A.H i).nr (U i)) atTop (𝓝 (-profile f (F.z s))) := by
  have hz := hs.valid.level hv
  have hp := (B_pos (levels_open hz)).ne'
  have h₁ := h₀.z₁_limit hs hv ht
  have h₂ := h₀.z₂_limit hs hv ht
  have he := h₀.freeze_height hh hu
  have hl := ((h₀.sensor_zero U).div ((B_cont.tendsto _).comp h₂) hp).sub
    (he.along hz tendsto_id h₂)
  have hr := ((h₀.sensor_zero U).div ((B_cont.tendsto _).comp h₁) hp).sub
    (he.along hz tendsto_id h₁)
  simp only [zero_div,zero_sub,Pi.div_apply,Function.comp_apply,id_eq] at hl hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun i => ?_) (fun i => ?_)
  · have hb := B_pos (levels_open ((h₀.good i).read₂ ((A.H i).f (U i))).data.level)
    rw [sub_le_iff_le_add,div_le_iff₀ hb,mul_comm]
    exact ((h₀.good i).sandwich (h₀.pos i) _).2
  have hb := B_pos (levels_open ((h₀.good i).read₁ (U i)).data.level)
  rw [le_sub_iff_add_le,le_div_iff₀ hb,mul_comm]
  exact ((h₀.good i).sandwich (h₀.pos i) _).1

theorem Coupling.Good.cross_secant (h₀ : H.Good W V k K ε η) (ha : 0 < H.amp) (t : ℝ) :
    ∃ y ∈ uIcc (H.Q.z (H.f t)) (H.P.z t),
      H.nz t = -(H.nr t*H.P.z t + H.first t (H.P.z t))/Plan.slope H.Q.Q (H.f t) y := by
  have hq := h₀.read₂ (H.f t)
  have hi := Set.ordConnected_Ico.uIcc_subset hq.data.level (h₀.read₁ t).data.level
  obtain ⟨y,hy,he⟩ := Moving.secant (D := Plan.slope H.Q.Q (H.f t))
    (F := shapePosition (centered H.Q.Q (H.f t)) (shift H.Q.Q (H.f t)))
    (a := H.Q.z (H.f t)) (b := H.P.z t) (fun x hx =>
      (shapePosition_deriv hq.reg.smooth.continuousOn _ (levels_open (hi hx))).congr_deriv
        (sub_add_cancel _ _))
  have hp := slope_pos hq (levels_open (hi hy))
  refine ⟨y,hy,?_⟩
  rw [← h₀.position_gap ha t,he,nz]
  field_simp
  ring

end Twin

end PeriodicFronts

module
public import Solutions.PassClimb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform fast departure after the fixed downstream section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

structure Route (m η : ℝ) (U : Arc) (a b c : ℝ) : Prop extends Climb m η U a b c where
  fast : ∀ t ∈ Icc c U.stop, 1/512 ≤ U.h t

namespace Climb
variable (p' : Climb m η U a b c)
include p'

theorem final_x (ht : t ∈ Icc c U.stop) : U.x t ≤ edge :=
  p'.end_bound ⟨(p'.time.1.trans p'.ac).le.trans ht.1,ht.2⟩

theorem tilted (hs : η ≤ 1/100000000) (ht : t ∈ Icc c U.stop) :
    G fold ≤ U.z t+100000*η*(U.x t-bridge) := by
  let f := fun s => U.z s+100000*η*(U.x s-bridge)
  have hc : G fold < f c := by simpa [f,p'.bridge_hit] using p'.bridge_z
  rcases ht.1.eq_or_lt with rfl|hlt
  · exact hc.le
  have hf : Continuous f := p'.cz.add (continuous_const.mul (p'.cx.sub continuous_const))
  refine (above_barrier hf.continuousOn hlt hc.le ?_).le
  intro s hu he
  have hx := p'.final_x (Icc_subset_Icc_right ht.2 hu)
  have hd : HasDerivAt f (U.v s+20000*U.h s) s := by
    have := p'.relax
    refine ((p'.dz s).fun_add (((p'.dx s).sub_const bridge).const_mul (100000*η))).congr_deriv ?_
    field_simp
    <;> ring
  refine ⟨_,hd,?_⟩
  unfold f at he
  rcases le_total (U.x s) bridge with hl|hl
  · have hh : 0 ≤ U.h s := by
      unfold Arc.h
      linarith only [he,G_gap hx,sq_nonneg (U.x s-fold),
        mul_nonpos_of_nonneg_of_nonpos p'.relax.le (sub_nonpos.mpr hl)]
    linarith only [hh,p'.pos,p'.ascend s hl]
  have hu : U.x s-bridge ≤ 1 := by
    unfold edge at hx
    unfold bridge
    linarith only [hx,unit_range.2]
  unfold Arc.h
  linarith only [he,(abs_le.mp (p'.boundedV s)).1,G_down hl hx,
    mul_le_mul_of_nonneg_left hu p'.relax.le,hs]

theorem no_return (hs : η ≤ 1/100000000) (ht : t ∈ Icc c U.stop) :
    bridge ≤ U.x t := by
  rcases ht.1.eq_or_lt with rfl|hlt
  · exact p'.bridge_hit.ge
  refine (above_barrier p'.cx.continuousOn hlt p'.bridge_hit.ge ?_).le
  intro s hu he
  have hl := p'.tilted hs (Icc_subset_Icc_right ht.2 hu)
  refine ⟨_,p'.dx s,div_pos ?_ (mul_pos (by norm_num) p'.relax)⟩
  rw [he,sub_self,mul_zero,add_zero] at hl
  rw [Arc.h,he]
  linarith only [hl,G_down le_rfl bridge_edge.le]

theorem route (hs : η ≤ 1/100000000) : Route m η U a b c := by
  refine ⟨p',fun t ht => ?_⟩
  have hx := p'.final_x ht
  have hu : U.x t-bridge ≤ 1 := by
    unfold edge at hx
    unfold bridge
    linarith only [hx,unit_range.2]
  unfold Arc.h
  linarith only [hs,mul_le_mul_of_nonneg_left hu p'.relax.le,p'.tilted hs ht,
    G_down (p'.no_return hs ht) hx]

end Climb

namespace Route
variable (p' : Route m η U a b c)
include p'

theorem h_pos (ht : t ∈ Icc a U.stop) : 0 < U.h t := by
  rcases le_total t c with h|h
  · exact p'.positive t ⟨ht.1,h⟩
  exact lt_of_lt_of_le (by norm_num) (p'.fast t ⟨h,ht.2⟩)

theorem increasing_field : StrictMonoOn U.x (Icc a U.stop) :=
  p'.increasing fun _ ht => p'.h_pos ht

theorem duration_fast : U.stop-c ≤ 2560*η := by
  have hp := p'.relax
  have he : 1/(2560*η)*(U.stop-c) ≤ U.x U.stop-U.x c := by
    apply rate_min p'.bridge_time.le p'.cx.continuousOn
    intro t ht
    refine ⟨_,p'.dx t,?_⟩
    have hh := p'.fast _ (Ioo_subset_Icc_self ht)
    field_simp
    linarith only [hh]
  rw [p'.endX,p'.bridge_hit] at he
  have hh : edge-bridge ≤ 1 := by unfold edge bridge; linarith only [unit_range.2]
  have hl := he.trans hh
  rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul] at hl

end Route

theorem Run.route (r' : Run m η U) (hs : η ≤ m/100000) (ht : η ≤ 1/100000000) :
    ∃ a b c, Route m η U a b c := by
  obtain ⟨a,h⟩ := r'.incoming
  obtain ⟨b,c,h'⟩ := h.climb hs
  exact ⟨a,b,c,h'.route ht⟩

end Passage

end PeriodicFronts

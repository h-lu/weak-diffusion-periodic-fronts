module
public import Solutions.PassSprint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Landing in the original physical coordinates and the normalized observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

theorem Frame.landing (p' : Frame k K ε η P) (hi : Side i)
    (h : Route m η (arc i P) a b c) : P.Landing i a := by
  refine ⟨h.time,(x_mark hi).mp h.hit,fun t ht he => (h.before t ht).ne ((x_mark hi).mpr he),
    fun t ht => ?_,fun t ht => ?_⟩
  · rw [← p'.dz_eq]
    exact h.pos.trans_le (h.speed ht)
  rw [← p'.dx_eq,(h.dx t).deriv]
  exact div_pos (h.h_pos ht) (mul_pos (by norm_num) h.relax)

theorem arc_phase (hi : Side i) (P : Leg d) (a t : ℝ) :
    (arc i P).phase a t = (sensor P.Y t-sensor P.Y P.start)/(sensor P.Y a-sensor P.Y P.start) := by
  unfold Arc.phase Arc.rise
  simp only [arc,← mul_sub,sub_sub_sub_cancel_right]
  have h : i ≠ 0 := by rcases hi with rfl|rfl <;> norm_num
  exact mul_div_mul_left _ _ h

theorem Arc.phase_start (U : Arc) (a : ℝ) : U.phase a U.start = 0 := by simp [phase]

namespace Incoming
variable (p' : Incoming m η U a)
include p'

theorem rise_pos : 0 < U.rise a := one_pos.trans_le p'.rise.1

theorem phase_end : U.phase a a = 1 := div_self p'.rise_pos.ne'

theorem phase_cont : Continuous (U.phase a) := (p'.cz.sub continuous_const).div_const _

theorem dphase (t : ℝ) : HasDerivAt (U.phase a) (U.v t/U.rise a) t :=
  ((p'.dz t).sub_const _).div_const _

theorem phase_pos (ht : t ∈ Icc U.start a) : 0 < U.v t/U.rise a :=
  div_pos (p'.pos.trans_le (p'.speed ht)) p'.rise_pos

theorem phase_rate (ht : t ∈ Icc U.start a) : U.v t/U.rise a ≤ 20 := by
  apply (div_le_iff₀ p'.rise_pos).mpr
  linarith only [(abs_le.mp (p'.boundedV t)).2,p'.rise.1]

theorem phase_inc : StrictMonoOn (U.phase a) (Icc U.start a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p'.phase_cont.continuousOn
  intro t ht
  rw [(p'.dphase t).deriv]
  exact p'.phase_pos (interior_subset ht)

theorem phase_range (ht : t ∈ Icc U.start a) : U.phase a t ∈ Icc (0:ℝ) 1 := by
  have hl := p'.phase_inc.monotoneOn (left_mem_Icc.mpr p'.time.1.le) ht ht.1
  have hu := p'.phase_inc.monotoneOn ht (right_mem_Icc.mpr p'.time.1.le) ht.2
  rw [U.phase_start] at hl
  rw [p'.phase_end] at hu
  exact ⟨hl,hu⟩

theorem affine (t : ℝ) : U.z t = (1-U.phase a t)*U.z U.start+U.phase a t*U.z a := by
  have he := div_mul_cancel₀ (U.z t-U.z U.start) p'.rise_pos.ne'
  change U.phase a t*(U.z a - U.z U.start) = _ at he
  linarith only [he]

theorem midpoint : ∃ t ∈ Ioo U.start a, U.phase a t = 1/2 := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc p'.time.1.le p'.phase_cont.continuousOn
    (show 1/2 ∈ Icc (U.phase a U.start) (U.phase a a) by
      rw [U.phase_start,p'.phase_end]; norm_num)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩
  · intro h
    rw [← h,U.phase_start] at he
    norm_num at he
  intro h
  rw [h,p'.phase_end] at he
  norm_num at he

end Incoming

end Passage

end PeriodicFronts

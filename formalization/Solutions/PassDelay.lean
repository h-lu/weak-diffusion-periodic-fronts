module
public import Solutions.PassFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Elapsed time after the fold at the quadratic scale
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

def Arc.timer (U : Arc) (η ρ t : ℝ) := η/ρ - η/(U.x t-fold+ρ)

namespace Climb
variable (p' : Climb m η U a b c) (hρ : Scale η ρ)
include p' hρ

theorem depart_size (ht : t ∈ Icc b c) : lo m*ρ^2+(U.x t-fold)^2 ≤ U.h t := by
  have hh := (p'.fold_size hρ).1
  rw [Arc.h,p'.fold_hit] at hh
  rw [Arc.h]
  linarith only [hh,p'.rise_after ht,G_gap ((p'.post ht).2.trans bridge_edge.le)]

theorem timer_den (ht : t ∈ Icc b c) : 0 < U.x t-fold+ρ :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (p'.post ht).1) hρ.pos

theorem timer_deriv (ht : t ∈ Icc b c) : HasDerivAt (U.timer η ρ)
    (U.h t / (5*(U.x t-fold+ρ)^2)) t := by
  have h := p'.timer_den hρ ht
  have := p'.relax
  have hd : HasDerivAt (fun s => U.x s-fold+ρ) (U.h t/(5*η)) t :=
    ((p'.dx t).sub_const fold).add_const ρ
  refine (((hasDerivAt_const t η).div hd h.ne').const_sub (η/ρ)).congr_deriv ?_
  field_simp
  <;> ring

theorem timer_speed (ht : t ∈ Icc b c) :
    lo m/10 ≤ U.h t / (5*(U.x t-fold+ρ)^2) := by
  have hp := p'.timer_den hρ ht
  rw [le_div_iff₀ (by positivity)]
  have hs : (U.x t-fold+ρ)^2 ≤ 2*((U.x t-fold)^2+ρ^2) := by
    linarith only [sq_nonneg (U.x t-fold-ρ)]
  linarith only [mul_le_mul_of_nonneg_left hs (lo_pos p'.pos).le,p'.depart_size hρ ht,
    mul_le_mul_of_nonneg_right (lo_one p'.small) (sq_nonneg (U.x t-fold))]

theorem duration_fold : c-b ≤ (10/lo m)*ρ^2 := by
  have hh : lo m/10*(c-b) ≤ U.timer η ρ c-U.timer η ρ b :=
    rate_lower p'.fold_time.2 (fun _ ht =>
      (p'.timer_deriv hρ ht).continuousAt.continuousWithinAt) (fun _ ht =>
      ⟨_,p'.timer_deriv hρ (Ioo_subset_Icc_self ht),p'.timer_speed hρ (Ioo_subset_Icc_self ht)⟩)
  have he : U.timer η ρ b = 0 := by simp [Arc.timer,p'.fold_hit]
  have hu : U.timer η ρ c ≤ ρ^2 := by
    rw [Arc.timer,show η/ρ = ρ^2 by rw [hρ.cube,pow_succ]; exact mul_div_cancel_right₀ _ hρ.pos.ne']
    exact sub_le_self _ (div_nonneg p'.relax.le
      (p'.timer_den hρ (right_mem_Icc.mpr p'.fold_time.2.le)).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ (lo_pos p'.pos)]
  linarith only [hh,he,hu]

end Climb

theorem Scale.sq_le (hρ : Scale η ρ) : η ≤ ρ^2 := by
  rw [hρ.cube,pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) hρ.small

def periodC (m : ℝ) := 10/lo m + 2560
def tailMin (m : ℝ) := min (lo m) (1/512)

theorem tailMin_pos (hm : 0 < m) : 0 < tailMin m := lt_min (lo_pos hm) (by norm_num)

theorem Route.duration_after (p' : Route m η U a b c) (hρ : Scale η ρ) :
    U.stop-b ≤ periodC m*ρ^2 := by
  unfold periodC
  linarith only [p'.duration_fast,p'.duration_fold hρ,hρ.sq_le]

theorem Route.after_size (p' : Route m η U a b c) (hρ : Scale η ρ)
    (ht : t ∈ Icc b U.stop) : tailMin m*ρ^2 ≤ U.h t := by
  rcases le_total t c with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ρ)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (p'.depart_size hρ ⟨ht.1,h⟩))
  have he : ρ^2 ≤ 1 := by rw [sq]; exact (mul_le_of_le_one_right hρ.pos.le hρ.small).trans hρ.small
  exact (mul_le_of_le_one_right (tailMin_pos p'.pos).le he).trans
    ((min_le_right _ _).trans (p'.fast t ⟨h,ht.2⟩))

end Passage

end PeriodicFronts

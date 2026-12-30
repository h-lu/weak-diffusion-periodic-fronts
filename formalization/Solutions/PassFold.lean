module
public import Solutions.PassScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided bounds at every point of approach to the fold
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

def Arc.product (U : Arc) (ρ t : ℝ) := U.h t * width ρ (U.x t)

namespace Climb
variable (p' : Climb m η U a b c) (hρ : Scale η ρ)
include p'

theorem cont_product (ρ : ℝ) : Continuous (U.product ρ) :=
  p'.ch.mul ((continuous_const.sub p'.cx).add continuous_const)

include hρ

theorem at_product (ht : t ∈ Icc a b) (he : U.product ρ t = k*η) :
    HasDerivAt (U.product ρ)
      ((5*width ρ (U.x t)*U.v t - k*D (U.x t) - k^2*(η/(width ρ (U.x t))^2))/5) t := by
  have hd : HasDerivAt (fun s => width ρ (U.x s)) (-(U.h t/(5*η))) t :=
    ((p'.dx t).const_sub fold).add_const ρ
  have hw := hρ.width_pos (p'.pre ht)
  have hh := p'.relax
  have he' : U.h t = k*η/width ρ (U.x t) := (eq_div_iff hw.ne').mpr he
  refine ((p'.dh t).fun_mul hd).congr_deriv ?_
  rw [he']
  field_simp
  ring

theorem start_product : U.product ρ a ∈ Icc (lo m*η) (200*η) := by
  rw [Arc.product,p'.hit]
  have hw := hρ.width_mark
  have he := (hρ.width_range (show mark ∈ Icc mark fold from left_mem_Icc.mpr mark_fold.le)).2
  constructor
  · have hl := mul_le_mul p'.initial hw (by norm_num) p'.gap
    unfold lo
    linarith only [hl,mul_pos p'.pos p'.relax]
  have hu := p'.h_upper (right_mem_Icc.mpr p'.time.1.le)
  linarith only [mul_le_mul hu he (by linarith only [hw]) (by linarith only [hu,p'.gap])]

theorem product_bounds (ht : t ∈ Icc a b) : U.product ρ t ∈ Icc (lo m*η) (200*η) := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    exact p'.start_product hρ
  constructor
  · refine (above_barrier (p'.cont_product ρ).continuousOn h (p'.start_product hρ).1 ?_).le
    intro s hs he
    have hi := p'.pre (Icc_subset_Icc_right ht.2 hs)
    exact ⟨_,p'.at_product hρ (Icc_subset_Icc_right ht.2 hs) he,
      div_pos (hρ.low_sign p'.pos p'.small hi
        (p'.ascend _ (hi.2.trans fold_bridge.le))) (by norm_num)⟩
  refine (below_barrier (p'.cont_product ρ).continuousOn h (p'.start_product hρ).2 ?_).le
  intro s hs he
  have hi := p'.pre (Icc_subset_Icc_right ht.2 hs)
  exact ⟨_,p'.at_product hρ (Icc_subset_Icc_right ht.2 hs) he,
    div_neg_of_neg_of_pos (hρ.high_sign hi (abs_le.mp (p'.boundedV s)).2) (by norm_num)⟩

theorem fold_size : U.h b ∈ Icc (lo m*ρ^2) (200*ρ^2) := by
  have he := p'.product_bounds hρ (right_mem_Icc.mpr p'.fold_time.1.le)
  rw [Arc.product,p'.fold_hit,width,sub_self,zero_add,hρ.cube] at he
  constructor
  · apply le_of_mul_le_mul_right _ hρ.pos
    linarith only [he.1]
  apply le_of_mul_le_mul_right _ hρ.pos
  linarith only [he.2]

theorem approach_size (ht : t ∈ Icc a b) : U.h t ∈ Icc (lo m*η/2) (200*ρ^2) := by
  have he := p'.product_bounds hρ ht
  have hf := hρ.width_range (p'.pre ht)
  have hp := p'.positive t (Icc_subset_Icc_right p'.fold_time.2.le ht)
  rw [Arc.product] at he
  constructor
  · linarith only [he.1,mul_le_mul_of_nonneg_left hf.2 hp.le]
  apply le_of_mul_le_mul_right _ hρ.pos
  have hu := he.2
  rw [hρ.cube] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hf.1 hp.le]

theorem approach_compare (hs : s ∈ Icc a t) (ht : t ∈ Icc a b) :
    lo m*U.h s ≤ 200*U.h t := by
  have hi := Icc_subset_Icc_right ht.2 hs
  have hl := (p'.product_bounds hρ ht).1
  have hu := (p'.product_bounds hρ hi).2
  have hj : Icc a b ⊆ Icc a c := Icc_subset_Icc_right p'.fold_time.2.le
  have hmono := p'.inc.monotoneOn (hj hi) (hj ht) hs.2
  have hw : width ρ (U.x t) ≤ width ρ (U.x s) := by unfold width; linarith only [hmono]
  rw [Arc.product] at hu hl
  have hh := (mul_le_mul_of_nonneg_left hw (p'.positive _ (hj hi)).le).trans hu
  apply le_of_mul_le_mul_right _ (hρ.width_pos (p'.pre ht))
  linarith only [hl,mul_le_mul_of_nonneg_left hh (lo_pos p'.pos).le]

end Climb

end Passage

end PeriodicFronts

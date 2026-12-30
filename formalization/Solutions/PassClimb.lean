module
public import Solutions.PassLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From the midpoint through the fold to the fixed downstream section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

theorem G_drop (x : ℝ) : G fold - G x = 10*(x-fold)^2*(2*unit-x) := by
  unfold G fold
  linear_combination -30*(x+unit)*unit_sq

theorem G_gap (hx : x ≤ edge) : (x-fold)^2 ≤ G fold-G x := by
  rw [G_drop,mul_comm 10,mul_assoc]
  apply le_mul_of_one_le_right (sq_nonneg _)
  unfold edge at hx
  linarith only [unit_range.1,hx]

theorem G_down (hl : bridge ≤ x) (hu : x ≤ edge) : 1/256 ≤ G fold-G x := by
  apply le_trans _ (G_gap hu)
  have he : 1/16 ≤ x-fold := by unfold fold; unfold bridge at hl; linarith only [hl,unit_range.1]
  exact (by norm_num : (1:ℝ)/256 ≤ (1/16)^2).trans (pow_le_pow_left₀ (by norm_num) he 2)

namespace Run
variable (r' : Run m η U)
include r'

theorem end_bound (ht : t ∈ Icc U.start U.stop) : U.x t ≤ edge := by
  rcases ht.1.eq_or_lt with he|hl
  · rw [← he,r'.beginX]
    exact (edge_mark.trans mark_edge).le
  rcases ht.2.eq_or_lt with he|hu
  · rw [he,r'.endX]
  exact (r'.first t ⟨hl,hu⟩).le

theorem increasing (hp : ∀ t ∈ Icc a b, 0 < U.h t) : StrictMonoOn U.x (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) r'.cx.continuousOn ?_
  intro t ht
  rw [(r'.dx t).deriv]
  exact div_pos (hp t (interior_subset ht)) (mul_pos (by norm_num) r'.relax)

end Run

structure Climb (m η : ℝ) (U : Arc) (a b c : ℝ) : Prop extends Incoming m η U a where
  fold_time : b ∈ Ioo a c
  bridge_time : c < U.stop
  fold_hit : U.x b = fold
  bridge_hit : U.x c = bridge
  positive : ∀ t ∈ Icc a c, 0 < U.h t
  initial : m/120*η ≤ U.h a

theorem Incoming.climb (p' : Incoming m η U a) (hs : η ≤ m/100000) :
    ∃ b c, Climb m η U a b c := by
  obtain ⟨c,hc,hx,he,_⟩ := first_up p'.cx.continuousOn p'.time.2.le
    (p'.hit.trans_lt mark_bridge) (bridge_edge.le.trans_eq p'.endX.symm)
  have hh := p'.final_speed hs
  have ha := lt_of_lt_of_le (mul_pos (div_pos p'.pos (by norm_num)) p'.relax) hh
  have hp (t : ℝ) (ht : t ∈ Icc a c) : 0 < U.h t := by
    rcases ht.1.eq_or_lt with h|h
    · rwa [← h]
    refine above_barrier p'.ch.continuousOn h ha.le ?_
    intro s hu hz
    have hj := Icc_subset_Icc_right ht.2 hu
    have hb : U.x s ≤ bridge := by
      rcases hj.2.eq_or_lt with h|h
      · rw [h,hx]
      exact (he s ⟨hj.1,h⟩).le
    refine ⟨_,p'.dh s,?_⟩
    rw [hz,zero_div,mul_zero,sub_zero]
    exact p'.pos.trans_le (p'.ascend s hb)
  obtain ⟨b,hb,hx',_,_⟩ := first_up p'.cx.continuousOn hc.1.le
    (p'.hit.trans_lt mark_fold) (fold_bridge.le.trans_eq hx.symm)
  refine ⟨b,c,p',⟨hb.1,hb.2.lt_of_ne ?_⟩,hc.2.lt_of_ne ?_,hx',hx,hp,hh⟩
  · rintro rfl
    exact fold_bridge.ne (hx'.symm.trans hx)
  rintro rfl
  exact bridge_edge.ne (hx.symm.trans p'.endX)

namespace Climb
variable (p' : Climb m η U a b c)
include p'

theorem ac : a < c := p'.fold_time.1.trans p'.fold_time.2

theorem inc : StrictMonoOn U.x (Icc a c) := p'.increasing p'.positive

theorem range (ht : t ∈ Icc a c) : U.x t ∈ Icc mark bridge := by
  rw [← p'.hit,← p'.bridge_hit]
  exact ⟨p'.inc.monotoneOn (left_mem_Icc.mpr p'.ac.le) ht ht.1,
    p'.inc.monotoneOn ht (right_mem_Icc.mpr p'.ac.le) ht.2⟩

theorem pre (ht : t ∈ Icc a b) : U.x t ∈ Icc mark fold := by
  have hi := Icc_subset_Icc_right p'.fold_time.2.le ht
  exact ⟨(p'.range hi).1,(p'.inc.monotoneOn hi (Ioo_subset_Icc_self p'.fold_time)
    ht.2).trans_eq p'.fold_hit⟩

theorem post (ht : t ∈ Icc b c) : U.x t ∈ Icc fold bridge := by
  have hi := Icc_subset_Icc_left p'.fold_time.1.le ht
  exact ⟨p'.fold_hit.symm.trans_le
    (p'.inc.monotoneOn (Ioo_subset_Icc_self p'.fold_time) hi ht.1),(p'.range hi).2⟩

theorem rise_after (ht : t ∈ Icc b c) : U.z b ≤ U.z t := by
  have hh := p'.z_gain ht.1 (fun _ hx =>
    (p'.post (Icc_subset_Icc_right ht.2 hx)).2)
  exact sub_nonneg.mp ((mul_nonneg p'.pos.le (sub_nonneg.mpr ht.1)).trans hh)

theorem bridge_z : G fold < U.z c := by
  have h := p'.positive b (Ioo_subset_Icc_self p'.fold_time)
  rw [Arc.h,p'.fold_hit] at h
  exact (sub_pos.mp h).trans_le (p'.rise_after (right_mem_Icc.mpr p'.fold_time.2.le))

end Climb

end Passage

end PeriodicFronts

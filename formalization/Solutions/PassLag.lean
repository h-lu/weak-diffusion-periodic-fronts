module
public import Solutions.PassEntrance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on the fast equation during landing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

namespace Incoming
variable (p' : Incoming m η U a)
include p'

theorem h_lower (ht : t ∈ Icc U.start a) : -2 ≤ U.h t := by
  refine stay_ge ht.1 p'.ch.continuousOn p'.start_h.1 ?_
  intro s hs he
  have hi := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
  have hd := (show (0:ℝ) ≤ 1 by norm_num).trans (p'.d_range hi).1
  have hh := div_nonpos_of_nonpos_of_nonneg (show U.h s ≤ 0 by linarith only [he])
    (mul_pos (by norm_num : (0:ℝ)<5) p'.relax).le
  exact ⟨_,p'.dh s,sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hd hh).trans
    (p'.pos.le.trans (p'.speed hi)))⟩

theorem h_upper (ht : t ∈ Icc U.start a) : U.h t ≤ 100*η := by
  have hp := p'.relax
  refine stay_le ht.1 p'.ch.continuousOn (p'.start_h.2.trans (by positivity)) ?_
  intro s hs he
  have hi := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
  have hv : 20 ≤ U.h s/(5*η) := (le_div_iff₀ (by positivity)).mpr (by linarith only [he])
  exact ⟨_,p'.dh s,sub_nonpos.mpr ((abs_le.mp (p'.boundedV s)).2.trans
    (hv.trans (le_mul_of_one_le_left (by linarith only [hv]) (p'.d_range hi).1)))⟩

theorem elapsed_gap (ht : t ∈ Icc U.start a) : -(15*η) ≤ (t-U.start)*U.h t := by
  have hp := p'.relax
  refine stay_ge (f := fun s => (s-U.start)*U.h s) ht.1
    ((continuous_id'.sub continuous_const).mul p'.ch).continuousOn
    (by simp only [sub_self,zero_mul]; linarith only [hp]) ?_
  intro s hs he
  have hi := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
  refine ⟨_,((hasDerivAt_id' s).sub_const U.start).fun_mul (p'.dh s),?_⟩
  have hv : (s-U.start)*(U.h s/(5*η)) ≤ -3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [he]
  have hl := mul_le_mul_of_nonpos_right (p'.d_range hi).1
    (show (s-U.start)*(U.h s/(5*η)) ≤ 0 by linarith only [hv])
  have hh := mul_nonneg (sub_nonneg.mpr hs.1.le) (p'.pos.le.trans (p'.speed hi))
  linarith only [hl,hv,hh,p'.h_lower hi]

theorem late (ht : t ∈ Icc U.start a) (hd : 1/40 ≤ t-U.start) :
    |U.h t| ≤ 600*η := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr (by linarith only [hd] : U.start < t))
    linarith only [p'.elapsed_gap ht,mul_le_mul_of_nonneg_right hd p'.relax.le]
  linarith only [p'.h_upper ht,p'.relax]

theorem late_phase (ht : t ∈ Icc U.start a) (hd : 1/2 ≤ U.phase a t) :
    |U.h t| ≤ 600*η := by
  have hr := p'.rise.1
  rw [Arc.phase,le_div_iff₀ (by linarith only [hr] : 0 < U.rise a)] at hd
  exact p'.late ht (by linarith only [hr,hd,(abs_le.mp (p'.z_rate ht.1)).2])

theorem final_speed (hs : η ≤ m/100000) : m/120*η ≤ U.h a := by
  let s := a-1/40
  let f := fun t => m/120*η - 25000*η*(a-t)
  have h₁ : s ∈ Icc U.start a := by
    unfold s
    constructor <;> linarith only [p'.duration]
  have hh : f s ≤ U.h s := by
    have hl := (abs_le.mp (p'.late h₁ (by unfold s; linarith only [p'.duration]))).1
    unfold f s
    linarith only [hl,mul_le_mul_of_nonneg_right p'.small p'.relax.le,p'.relax]
  suffices f a ≤ U.h a by simpa [f] using this
  have hf : Continuous f := continuous_const.sub
    (continuous_const.mul (continuous_const.sub continuous_id'))
  refine under h₁.2 hf.continuousOn p'.ch.continuousOn hh ?_
  intro t ht he
  have hu := Icc_subset_Icc_left h₁.1 (Ioo_subset_Icc_self ht)
  have hd : HasDerivAt f (25000*η) t := by
    refine ((((hasDerivAt_id' t).const_sub a).const_mul (25000*η)).const_sub _).congr_deriv ?_
    ring
  refine ⟨_,_,hd,p'.dh t,?_⟩
  have hz : U.h t/(5*η) ≤ m/600 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) p'.relax)).mpr
    unfold f at he
    linarith only [he,mul_nonneg p'.relax.le (sub_nonneg.mpr ht.2.le)]
  have hb := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ D (U.x t) by linarith only [(p'.d_range hu).1])
  linarith only [hs,hb,mul_le_mul_of_nonneg_right (p'.d_range hu).2 p'.pos.le,
    p'.speed hu,p'.pos]

end Incoming

end Passage

end PeriodicFronts

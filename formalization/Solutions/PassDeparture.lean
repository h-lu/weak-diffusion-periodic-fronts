module
public import Solutions.PassApproach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided rate control after the fold including the change of velocity sign
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

theorem after_rate (hi : |i| = 1) (hz : 0 < i*z) (hM : 0 ≤ M)
    (hw : |w| ≤ C*(|z|+M)) (hL : 0 < L) (hu : |v| ≤ 20) (hv : 0 ≤ v ∨ 1/512 ≤ L) :
    i*(w-v*(z/L)) ≤ (C+10240)*(|z|+M) := by
  have hp (y : ℝ) : i*y ≤ |y| := (le_abs_self _).trans_eq (by rw [abs_mul,hi,one_mul])
  have he : -(v*(i*z/L)) ≤ 10240*|z| := by
    have hh := div_pos hz hL
    rcases hv with hv|hv
    · exact (neg_nonpos.mpr (mul_nonneg hv hh.le)).trans (by positivity)
    have hr : i*z/L ≤ 512*|z| := by
      rw [div_le_iff₀ hL]
      linarith only [hp z,mul_le_mul_of_nonneg_left hv (abs_nonneg z)]
    linarith only [hr,mul_le_mul_of_nonneg_right (abs_le.mp hu).1 hh.le]
  rw [mul_sub,show i*(v*(z/L)) = v*(i*z/L) by ring]
  linarith only [hp w,hw,he,hM]

/-- Comparison at a terminal point with the maximizing sign chosen there. -/
theorem abs_increment (hst : s ≤ t) (hc : ContinuousOn g (Icc s t)) (hK : 0 ≤ K)
    (hd : ∀ x ∈ Ioo s t, ∀ i : ℝ, |i| = 1 → 0 < i*g x →
      ∃ v, HasDerivAt g v x ∧ i*v ≤ K) : |g t| ≤ |g s|+K*(t-s) := by
  obtain ⟨i,hi,he⟩ := orient (g t)
  let h := fun x => |g s|+K*(x-s)
  have hh (x : ℝ) : HasDerivAt h K x := by
    refine ((((hasDerivAt_id' x).sub_const s).const_mul K).const_add _).congr_deriv ?_
    ring
  rw [← he]
  refine under (f := fun x => i*g x) (g := h) hst (continuousOn_const.mul hc)
    (fun x _ => (hh x).continuousAt.continuousWithinAt) ?_ ?_
  · have he := le_abs_self (i*g s)
    rwa [abs_mul,hi,one_mul,← show h s = |g s| by simp [h]] at he
  intro x hx he'
  have hp : 0 ≤ h x := add_nonneg (abs_nonneg _) (mul_nonneg hK (sub_nonneg.mpr hx.1.le))
  obtain ⟨v,hv,hu⟩ := hd x hx i hi (hp.trans_lt he')
  exact ⟨_,_,hv.const_mul i,hh x,hu⟩

namespace Estimate
variable (p' : Estimate m C M η ρ U T a b c e j o f)
include p'

theorem rate_post (ht : t ∈ Ioo b U.stop) (hi : |i| = 1) (hz : 0 < i*gapZ U T f t) :
    ∃ v, HasDerivAt (gapZ U T f) v t ∧ i*v ≤ (C+10240)*(|gapZ U T f t|+M) := by
  have hj : t ∈ Ioo a U.stop := ⟨p'.fst.fold_time.1.trans ht.1,ht.2⟩
  have hk := Ioo_subset_Icc_self hj
  refine ⟨_,p'.dgapZ hj,after_rate hi hz p'.error_nn (p'.driver_same hk)
    (p'.snd.h_pos (p'.after hk)) (p'.snd.boundedV _) ?_⟩
  rcases le_total t c with h|h
  · have hh := p'.first_part ⟨hj.1.le,h⟩
    exact Or.inl (p'.snd.pos.le.trans (p'.snd.ascend _ (p'.snd.range hh).2))
  exact Or.inr (p'.snd.fast _ (p'.last_part ⟨h,ht.2.le⟩))

theorem post_cont : ContinuousOn (gapZ U T f) (Icc b U.stop) :=
  p'.gapZ_cont.mono (Icc_subset_Icc_left p'.b_mem.1)

theorem gain_post (ht : t ∈ Icc b U.stop) (hn : 0 ≤ N)
    (hh : ∀ s ∈ Icc b U.stop, |gapZ U T f s| ≤ N) :
    |gapZ U T f t| ≤ |gapZ U T f b|+afterC m C*ρ^2*(N+M) := by
  have hC := p'.const_pos
  have hM := p'.error_nn
  have hp : 0 ≤ (C+10240)*(N+M) := by positivity
  apply le_trans (abs_increment ht.1 (p'.post_cont.mono (Icc_subset_Icc_right ht.2)) hp ?_)
  · have he : t-b ≤ periodC m*ρ^2 := (show t-b ≤ U.stop-b by linarith only [ht.2]).trans
      (p'.fst.duration_after p'.scale)
    unfold afterC
    linarith only [mul_le_mul_of_nonneg_left he hp]
  intro s hs i hi hz
  have hj : s ∈ Ioo b U.stop := ⟨hs.1,hs.2.trans_le ht.2⟩
  obtain ⟨v,hv,hv'⟩ := p'.rate_post hj hi hz
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hh _ (Ioo_subset_Icc_self hj)) le_rfl) (by positivity))⟩

end Estimate

end Passage

end PeriodicFronts

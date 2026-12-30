module
public import Solutions.TwinLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A weighted comparison for the normalized electric difference through landing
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

theorem damping_sign (hη : 0 < η) (hs : 1 ≤ s) (hu : |u| ≤ |x|) :
    x*((u-s*x)/(5*η)) ≤ 0 := by
  have hm : x*u ≤ x^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])
  rw [← mul_div_assoc]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith only [hm,mul_le_mul_of_nonneg_right hs (sq_nonneg x)]

def fieldLoss (m L E J D η : ℝ) := 5*η*E + L*D + J*((12000/m + 100*L)*η)

theorem elapsed_field {U T : Arc} (hp : Passage.Pair m η U T a b c e j o f)
    {E J : ℝ} (hM : 0 < M) (hL : 0 ≤ L) (hE : 0 ≤ E) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (ht : t ∈ Icc U.start a) (hl : t-U.start ≤ L)
    (hx : ∀ u, |gapX U T f u/M| ≤ E) (hz : ∀ u, |gapZ U T f u/M| ≤ D)
    (hr : ∀ u ∈ Ioo U.start a, |(deriv f u-1)/M| ≤ J) :
    |(t-U.start)*(gapX U T f t/M)| ≤ fieldLoss m L E J D η := by
  have he := hp.fst.relax
  have hm := hp.fst.pos
  have hc := hp.gapX_cont.mono (Icc_subset_Icc_right (ht.2.trans hp.fst.time.2.le))
  refine stay_abs (f := fun u => (u-U.start)*(gapX U T f u/M)) ht.1
    ((continuous_id'.sub continuous_const).continuousOn.mul (hc.div_const _)) ?_ ?_
  · rw [sub_self,zero_mul,abs_zero]
    unfold fieldLoss
    positivity
  intro u hu hb
  have hs : u ∈ Ioo U.start a := ⟨hu.1,hu.2.trans_le ht.2⟩
  have hv := Ioo_subset_Icc_self hs
  have hl' := (sub_le_sub hu.2.le (le_refl U.start)).trans hl
  let R := 5*η*(gapX U T f u/M)+(u-U.start)*(gapZ U T f u/M) +
    ((deriv f u-1)/M)*((u-U.start)*T.h (f u))
  have ha : |R| ≤ fieldLoss m L E J D η := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul,abs_of_pos (by positivity : 0 < 5*η)]
        exact mul_le_mul_of_nonneg_left (hx u) (by positivity)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
      exact mul_le_mul hl' (hz u) (abs_nonneg _) hL
    rw [abs_mul]
    exact mul_le_mul (hr u hs) (elapsed_lag hp hv hl') (abs_nonneg _) hJ
  have hq := sec_range (hp.snd.x_range (hp.before hv)) (hp.fst.x_range hv)
  have hd := damping_sign he hq.1 (ha.trans hb.le)
  refine ⟨_,?_,hd⟩
  refine (((hasDerivAt_id' u).sub_const U.start).fun_mul
    ((hp.dgapX hs).div_const M)).congr_deriv ?_
  unfold R
  field_simp
  ring

end Twin

end PeriodicFronts

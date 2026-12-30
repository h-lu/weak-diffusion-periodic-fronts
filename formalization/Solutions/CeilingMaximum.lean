module
public import Solutions.CeilingAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An upper bound from uniform decay at all high spatial maxima
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

/-- On a bounded spatial interval no initial time slice is required if
the solution is bounded from above and sufficiently high peaks decay at
a fixed rate. The bound is uniform over the infinite past. -/
theorem past_max {F : ST}
    (hc : ContinuousOn (Function.uncurry F) (plane (Icc a b)))
    (hu : ∀ t, ∀ x ∈ Icc a b, F t x ≤ C)
    (hl : ∀ t, F t a ≤ p) (hr : ∀ t, F t b ≤ p)
    (hp : 0 < δ)
    (hd : ∀ t, ∀ x ∈ Ioo a b, p ≤ F t x → IsLocalMax (F t) x →
      ∃ v, HasDerivAt (fun u => F u x) v t ∧ v ≤ -δ)
    (T : ℝ) (hx : x ∈ Icc a b) : F T x ≤ p := by
  by_contra! h
  let ε := δ/2
  let L := T - (C-p+1)/ε
  have he : 0 < ε := half_pos hp
  have hL : L < T := sub_lt_self _ (div_pos (by linarith only [h,hu T x hx]) he)
  let S := Icc L T ×ˢ Icc a b
  let J := fun q : ℝ × ℝ => F q.1 q.2 + ε*(q.1-T)
  have hJ : ContinuousOn J S :=
    (hc.mono (prod_mono (subset_univ _) Subset.rfl)).add
      (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hx' : (T,x) ∈ S := ⟨right_mem_Icc.mpr hL.le,hx⟩
  obtain ⟨⟨t,y⟩,⟨ht,hy⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨_,hx'⟩ hJ
  have ha : p < F t y + ε*(t-T) := by
    have hh : p < J (T,x) := by simpa [J] using h
    exact hh.trans_le (hm hx')
  have hT : p < F t y := ha.trans_le
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr ht.2)))
  have hy' : y ∈ Ioo a b := by
    exact ⟨lt_of_le_of_ne hy.1 (fun e => hT.not_ge (e ▸ hl t)),
      lt_of_le_of_ne hy.2 (fun e => hT.not_ge (e.symm ▸ hr t))⟩
  have ht' : L < t := by
    apply lt_of_le_of_ne ht.1
    intro hlt
    change L = t at hlt
    have hb : ε*(t-T) = -(C-p+1) := by
      rw [← hlt,show L-T = -((C-p+1)/ε) by unfold L; ring,mul_neg,mul_div_cancel₀ _ he.ne']
    linarith only [ha,hb,hu t y hy]
  have hs : IsLocalMax (F t) y := by
    filter_upwards [Icc_mem_nhds hy'.1 hy'.2] with z hz
    exact le_of_add_le_add_right (show F t z + ε*(t-T) ≤ F t y + ε*(t-T) from
      hm (show (t,z) ∈ S from ⟨ht,hz⟩))
  obtain ⟨v,hv,hv'⟩ := hd t y hy' hT.le hs
  have hj : HasDerivAt (fun u => J (u,y)) (v+ε) t :=
    (hv.fun_add (((hasDerivAt_id' t).sub_const T).const_mul ε)).congr_deriv (by ring)
  have hi := deriv_left_sign ht' hj.hasDerivWithinAt
    (fun u hu => hm (show (u,y) ∈ S from ⟨⟨hu.1,hu.2.trans ht.2⟩,hy⟩))
  unfold ε at hi
  linarith only [hi,hp,hv']

end Ceiling

end PeriodicFronts

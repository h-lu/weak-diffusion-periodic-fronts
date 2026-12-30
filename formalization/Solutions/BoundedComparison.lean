module
public import Solutions.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Whole-line comparison for bounded functions

A coercive perturbation gives a compact positive set, without a tail
condition or any global bound on spatial derivatives.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {a b t x ε L B C H M δ : ℝ} {u : ST}

def upperBarrier (a B H L δ : ℝ) : ST := fun t x =>
  B + H*(t-a) + δ*exp (L*(t-a)) * (1+x^2)

theorem upperBarrier_derivatives (a B H L δ t x : ℝ) :
    let A := δ*exp (L*(t-a))
    ContactDerivatives (upperBarrier a B H L δ) t x
      (H + L*A*(1+x^2)) (fun y => A*(2*y)) (2*A) := by
  dsimp only
  have hh := (((hasDerivAt_id' t).sub_const a).const_mul H).const_add B
  have he := ((((hasDerivAt_id' t).sub_const a).const_mul L).exp).const_mul δ
  refine ⟨(hh.add (he.mul_const _)).congr_deriv (by ring),Eventually.of_forall fun y => ?_,?_⟩
  · exact (((((hasDerivAt_id' y).pow 2).const_add 1).const_mul _).const_add _).congr_deriv
      (by ring)
  exact (((hasDerivAt_id' x).const_mul 2).const_mul _).congr_deriv (by ring)

theorem upperBarrier_strict (hε : 0 < ε) (hM : 0 ≤ M)
    {B : ℝ} (hB : |B| ≤ M) {A : ℝ} (hA : 0 < A) (x : ℝ) :
    ε*(2*A) + B*(A*(2*x)) < (2*ε + M + 1)*A*(1+x^2) := by
  have he : 2*B*x ≤ M*(1+x^2) := by
    have hf : 2*B*x ≤ 2*M*|x| := by
      rw [mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by norm_num)
      rw [abs_mul]
      gcongr
    have h : 2*|x| ≤ 1 + x^2 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
    exact hf.trans (by linarith only [mul_le_mul_of_nonneg_left h hM])
  have hh : 2*ε + 2*B*x < (2*ε + M + 1)*(1+x^2) := by
    nlinarith [mul_nonneg hε.le (sq_nonneg x)]
  linarith only [mul_lt_mul_of_pos_right hh hA]

theorem parabolic_upper (hε : 0 < ε) (hM : 0 ≤ M) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (univ : Set ℝ)))
    (hb : ∀ t ∈ Icc a b, ∀ x, u t x ≤ C) (h₀ : ∀ x, u a x ≤ B)
    (hd : ∀ t ∈ Ioc a b, ∀ x, 0 < u t x →
      ∃ (p : ℝ) (g : ℝ → ℝ) (q V : ℝ),
        ContactDerivatives u t x p g q ∧ |V| ≤ M ∧ p ≤ ε*q + V*g x + H) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ B + H*(t-a) := by
  let L := 2*ε + M + 1
  have hL : 0 < L := by unfold L; positivity
  have he : ∀ δ : ℝ, 0 < δ → ∀ t ∈ Icc a b, ∀ x, u t x ≤ upperBarrier a B H L δ t x := by
    intro δ hδ
    let w := upperBarrier a B H L δ
    have hw : Continuous (Function.uncurry w) := by unfold w upperBarrier Function.uncurry; fun_prop
    have hp : ∀ t ∈ Icc a b, ∀ x, δ*(1+x^2) ≤ w t x := by
      intro t ht x
      have hu := sub_nonneg.mpr ht.1
      have hg : 1 ≤ exp (L*(t-a)) := Real.one_le_exp_iff.mpr (by positivity)
      refine (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hδ.le hg)
        (by positivity : 0 ≤ 1+x^2)).trans ?_
      exact le_add_of_nonneg_left (by positivity : 0 ≤ B + H*(t-a))
    have h₁ : ∀ x, u a x - w a x ≤ 0 := by
      intro x
      refine sub_nonpos.mpr ((h₀ x).trans ?_)
      simp only [w,upperBarrier,sub_self,mul_zero,add_zero,exp_zero,mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have hk : ∃ R, ∀ t ∈ Icc a b, ∀ x, 0 < u t x - w t x → |x| ≤ R := by
      refine ⟨C/δ,fun t ht x hx => ?_⟩
      have hv := (hp t ht x).trans ((sub_pos.mp hx).le.trans (hb t ht x))
      rw [le_div_iff₀' hδ]
      exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|x|-1),sq_abs x] :
        |x| ≤ 1+x^2) hδ.le).trans hv
    have hi := parabolic_contact (u := fun t x => u t x - w t x) hε
      (hc.sub hw.continuousOn) h₁ hk
    refine fun t ht x => sub_nonpos.mp (hi ?_ t ht x)
    intro s hs z hz
    have hu := lt_trans ((show 0 < δ*(1+z^2) by positivity).trans_le
      (hp s (Ioc_subset_Icc_self hs) z)) (sub_pos.mp hz)
    obtain ⟨p,g,q,V,hj,hV,he⟩ := hd s hs z hu
    have hr := upperBarrier_strict hε hM hV (show 0 < δ*exp (L*(s-a)) by positivity) z
    refine ⟨_,_,_,V,hj.sub (upperBarrier_derivatives a B H L δ s z),?_⟩
    dsimp only [L]
    linarith only [hr,he]
  intro t ht x
  have hf : Tendsto (fun δ => upperBarrier a B H L δ t x) (𝓝[>] 0) (𝓝 (B + H*(t-a))) := by
    have h : Continuous (fun δ => upperBarrier a B H L δ t x) := by unfold upperBarrier; fun_prop
    simpa [upperBarrier] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ge_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact he δ hδ t ht x

theorem parabolic_abs_le (hε : 0 < ε) (hM : 0 ≤ M) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (univ : Set ℝ)))
    (hb : ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ C) (h₀ : ∀ x, |u a x| ≤ B)
    (hd : ∀ t ∈ Ioc a b, ∀ x, ∃ (p : ℝ) (g : ℝ → ℝ) (q V : ℝ),
        ContactDerivatives u t x p g q ∧ |V| ≤ M ∧ |p - (ε*q + V*g x)| ≤ H) :
    ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ B + H*(t-a) := by
  have h₁ := parabolic_upper hε hM hB hH hc
    (fun t ht x => (le_abs_self _).trans (hb t ht x)) (fun x => (le_abs_self _).trans (h₀ x))
  have h₂ := parabolic_upper (u := fun t x => -u t x) hε hM hB hH hc.neg
    (fun t ht x => (neg_le_abs _).trans (hb t ht x)) (fun x => (neg_le_abs _).trans (h₀ x))
  intro t ht x
  refine abs_le'.mpr ⟨h₁ ?_ t ht x,h₂ ?_ t ht x⟩
  · intro r hr z _
    obtain ⟨p,g,q,V,hj,hV,he⟩ := hd r hr z
    exact ⟨_,_,_,V,hj,hV,by linarith only [(abs_le.mp he).2]⟩
  intro r hr z _
  obtain ⟨p,g,q,V,hj,hV,he⟩ := hd r hr z
  exact ⟨_,_,_,V,hj.neg,hV,by linarith only [(abs_le.mp he).1]⟩

end PeriodicFronts

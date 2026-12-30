module
public import Solutions.BoundedComparison
public import Solutions.TravelBump
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Linear parabolic comparison with an integrable singular reaction rate

The difference equation has a potential involving a spatial slope. A
square-root time change in the exponential multiplier controls this term
even on the first interval for rough data.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε M C L t a b x y p q : ℝ} {u : ST} {g f : ℝ → ℝ}

def LinearAt (ε M C : ℝ) (u : ST) (t x : ℝ) : Prop :=
  ∃ (p : ℝ) (g : ℝ → ℝ) (q V c : ℝ),
    ContactDerivatives u t x p g q ∧ |V| ≤ M ∧ |c| ≤ C / √t ∧
      p = ε*q + V*g x + c*u t x

theorem LinearAt.neg (h : LinearAt ε M C u t x) :
    LinearAt ε M C (fun r z => -u r z) t x := by
  obtain ⟨p,g,q,V,c,hd,hV,hc,he⟩ := h
  exact ⟨_,_,_,V,c,hd.neg,hV,hc,by dsimp; rw [he]; ring⟩

theorem ContactDerivatives.mul_time {r : ℝ}
    (h : ContactDerivatives u t x p g q) (hf : HasDerivAt f r t) :
    ContactDerivatives (fun t x => f t * u t x) t x (r*u t x + f t*p)
      (fun z => f t * g z) (f t * q) :=
  ⟨hf.fun_mul h.time,h.space.mono fun _ hd => hd.const_mul _,h.slope.const_mul _⟩

def timeFactor (C t : ℝ) := exp (2*C*√t)

theorem timeFactor_deriv (C : ℝ) (ht : 0 < t) :
    HasDerivAt (timeFactor C) (C/√t * timeFactor C t) t := by
  apply (((Real.hasDerivAt_sqrt ht.ne').const_mul (2*C)).exp).congr_deriv
  unfold timeFactor
  ring

theorem timeFactor_pos (C t : ℝ) : 0 < timeFactor C t := exp_pos _

theorem timeFactor_cont (C : ℝ) : Continuous (timeFactor C) :=
  continuous_exp.comp (continuous_const.mul continuous_sqrt)

theorem linear_upper (hε : 0 < ε) (hM : 0 ≤ M) (hC : 0 ≤ C) (hu : OnStrips u)
    (hb : 0 < b) (hd : ∀ t ∈ Ioc 0 b, ∀ x, LinearAt ε M C u t x)
    (h₀ : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, u t x ≤ δ) (x : ℝ) :
    u b x ≤ 0 := by
  let w := fun t z => timeFactor (-C) t * u t z
  suffices hw : w b x ≤ 0 from nonpos_of_mul_nonpos_right hw (timeFactor_pos _ _)
  refine le_of_forall_pos_le_add ?_
  intro δ hδ
  rw [zero_add]
  obtain ⟨a,ha,h⟩ := (Eventually.and (Ioo_mem_nhdsGT hb : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 b)
    (h₀ δ hδ)).exists
  have he : ∀ t, timeFactor (-C) t ≤ 1 := fun t =>
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hC)) (sqrt_nonneg _))
  have hh : ∀ t z, u t z ≤ |u t z| → w t z ≤ |u t z| := by
    intro t z h'
    exact (mul_le_mul_of_nonneg_left h' (timeFactor_pos _ _).le).trans
      (mul_le_of_le_one_left (abs_nonneg _) (he _))
  obtain ⟨K,_,hk⟩ := hu.bounded a b ha.1
  have hc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ (univ : Set ℝ)) :=
    ((timeFactor_cont _).comp continuous_fst).continuousOn.mul
      (hu.cont.mono fun _ hp => ⟨ha.1.trans_le hp.1.1,mem_univ _⟩)
  have h₁ := parabolic_upper hε hM hδ.le (le_refl 0) hc
    (fun t ht z => (hh t z (le_abs_self _)).trans (hk t ht z))
    (fun z => (mul_le_mul_of_nonneg_left (h z) (timeFactor_pos _ _).le).trans
      (mul_le_of_le_one_left hδ.le (he a)))
  suffices h₂ : ∀ t ∈ Ioc a b, ∀ z, 0 < w t z →
      ∃ (p : ℝ) (g : ℝ → ℝ) (q V : ℝ), ContactDerivatives w t z p g q ∧
        |V| ≤ M ∧ p ≤ ε*q + V*g z + 0 by
    simpa only [zero_mul,add_zero] using h₁ h₂ b (right_mem_Icc.mpr ha.2.le) x
  intro t ht z hz
  have ht' := ha.1.trans ht.1
  obtain ⟨p,g,q,V,c,hj,hV,hc',hp⟩ := hd t ⟨ht',ht.2⟩ z
  refine ⟨_,_,_,V,hj.mul_time (timeFactor_deriv (-C) ht'),hV,?_⟩
  rw [hp,neg_div]
  have hf := mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc') hz.le
  unfold w at hf
  linarith only [hf]

theorem linear_strict (hε : 0 < ε) (ha : 0 < a) (hb : a < b) (hu : OnStrips u)
    (hd : ∀ t ∈ Ioc a b, ∀ z, LinearAt ε M C u t z)
    (hn : ∀ t ∈ Icc a b, ∀ z, 0 ≤ u t z) (hy : 0 < u a y) (x : ℝ) :
    0 < u b x := by
  let w := fun t z => timeFactor C t * u t z
  have hc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ (univ : Set ℝ)) :=
    ((timeFactor_cont _).comp continuous_fst).continuousOn.mul
      (hu.cont.mono fun _ hp => ⟨ha.trans_le hp.1.1,mem_univ _⟩)
  have hi : ∀ t ∈ Icc a b, ∀ z, 0 ≤ w t z :=
    fun _ ht _ => mul_nonneg (timeFactor_pos _ _).le (hn _ ht _)
  suffices hw : 0 < w b x from pos_of_mul_pos_right hw (timeFactor_pos _ _).le
  refine positive_propagation (M := M) hε hb hc hi
    (mul_pos (timeFactor_pos C a) hy) one_pos ?_
  intro t ht z _
  obtain ⟨p,g,q,V,c,hj,hV,hc',hp⟩ := hd t ht z
  refine ⟨_,_,_,V,hj.mul_time (timeFactor_deriv C (ha.trans ht.1)),hV,?_⟩
  rw [hp]
  have hf := mul_le_mul_of_nonneg_right ((neg_le_abs c).trans hc')
    (hi t (Ioc_subset_Icc_self ht) z)
  unfold w at hf
  linarith only [hf]

end PeriodicFronts

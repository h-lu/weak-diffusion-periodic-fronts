module
public import Solutions.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive propagation with bounded drift on the whole line

A translated compactly supported quartic subsolution reaches any given
point in any positive elapsed time. The second derivative at its support
boundary is never used in the contact argument.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {a b t x y ε A v ρ M L : ℝ} {u : ST}

def travelBump (a y v ρ A L : ℝ) : ST := fun t x =>
  A * exp (-L*(t-a)) * (max 0 (ρ^2 - (x-y-v*(t-a))^2))^2

theorem travelBump_cont (a y v ρ A L : ℝ) :
    Continuous (Function.uncurry (travelBump a y v ρ A L)) := by
  unfold travelBump Function.uncurry
  fun_prop

theorem travelBump_in (h : 0 < travelBump a y v ρ A L t x) :
    0 < ρ^2 - (x-y-v*(t-a))^2 := by
  by_contra! h'
  simp [travelBump,max_eq_left h'] at h

theorem travelBump_derivatives (h : 0 < travelBump a y v ρ A L t x) :
    let H := A * exp (-L*(t-a))
    let z := fun w => w-y-v*(t-a)
    let Q := fun w => ρ^2 - (z w)^2
    ContactDerivatives (travelBump a y v ρ A L) t x
      (H*(-L*(Q x)^2 + 4*v*z x*Q x)) (fun w => H*(-4*z w*Q w))
      (H*(8*(z x)^2 - 4*Q x)) := by
  dsimp only
  have he := travelBump_in h
  have hs : ∀ w : ℝ, HasDerivAt (fun r => r-y-v*(t-a)) 1 w :=
    fun w => ((hasDerivAt_id' w).sub_const _).sub_const _
  have hv := (((hasDerivAt_id' t).sub_const a).const_mul v).const_sub (x-y)
  have hQ := (hv.pow 2).const_sub (ρ^2)
  have hH := ((((hasDerivAt_id' t).sub_const a).const_mul (-L)).exp).const_mul A
  refine ⟨?_,?_,?_⟩
  · refine ((hH.mul (hQ.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [hQ.continuousAt.eventually (Ioi_mem_nhds he)] with r hr
    exact congrArg (fun w => A * exp (-L*(r-a)) * w^2) (max_eq_right (le_of_lt hr))
  · have hq := fun w => ((hs w).pow 2).const_sub (ρ^2)
    filter_upwards [(hq x).continuousAt.eventually (Ioi_mem_nhds he)] with w hw
    refine (((hq w).pow 2).const_mul (A * exp (-L*(t-a))) |>.congr_deriv
      (by simp only [Pi.pow_apply]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [(hq w).continuousAt.eventually (Ioi_mem_nhds hw)] with r hr
    exact congrArg (fun z => A * exp (-L*(t-a))*z^2) (max_eq_right (le_of_lt hr))
  · have hq := ((hs x).pow 2).const_sub (ρ^2)
    exact ((((hs x).const_mul (-4)).mul hq).const_mul _).congr_deriv (by simp only [Pi.pow_apply]; ring)

theorem travelBump_rate (hε : 0 < ε) (hρ : 0 < ρ) (v M : ℝ) :
    ∃ L : ℝ, ∀ z B H : ℝ, 0 < ρ^2-z^2 → |B| ≤ M → 0 < H →
      let Q := ρ^2-z^2
      H*(-L*Q^2 + 4*v*z*Q) < ε*(H*(8*z^2-4*Q)) + B*(H*(-4*z*Q)) := by
  let D := 4*(|v|+M)*ρ + 12*ε
  let E := ε*ρ^2
  have hE : 0 < E := by unfold E; positivity
  let L := D^2/(4*E)
  refine ⟨L,fun z B H hq hB hH => ?_⟩
  let Q := ρ^2-z^2
  have h₀ : D*Q ≤ L*Q^2 + E := by
    unfold L
    field_simp
    nlinarith only [sq_nonneg (D*Q - 2*E)]
  have hz : |z| ≤ ρ := le_of_sq_le_sq (by rw [sq_abs]; linarith) hρ.le
  have hm := (abs_nonneg _).trans hB
  have h₁ : (v+B)*z ≤ (|v|+M)*ρ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add le_rfl hB)
  have h₂ : -L*Q^2 + 4*v*z*Q < ε*(8*z^2-4*Q) + B*(-4*z*Q) := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ Q from hq.le)
    unfold D E at h₀
    have h₄ : ε*Q = ε*ρ^2 - ε*z^2 := by unfold Q; ring
    change 0 < ε*ρ^2 at hE
    linarith only [h₀,h₃,h₄,hE]
  dsimp only
  change H*(-L*Q^2 + 4*v*z*Q) < ε*(H*(8*z^2-4*Q)) + B*(H*(-4*z*Q))
  rw [mul_left_comm ε, mul_left_comm B, ← mul_add]
  exact mul_lt_mul_of_pos_left h₂ hH

def AboveHeat (ε M : ℝ) (u : ST) (t x : ℝ) : Prop :=
  ∃ (p : ℝ) (g : ℝ → ℝ) (q B : ℝ), ContactDerivatives u t x p g q ∧
    |B| ≤ M ∧ ε*q+B*g x ≤ p

theorem travelBump_width (hρ : 0 < ρ) {t z : ℝ}
    (h : 0 < travelBump a y v ρ A L t z) : |z-y-v*(t-a)| < ρ := by
  simpa only [abs_of_pos hρ] using sq_lt_sq.mp (sub_pos.mp (travelBump_in h))

theorem travelBump_below (hε : 0 < ε) (hρ : 0 < ρ) (hA : 0 < A)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (univ : Set ℝ)))
    (hn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (h₀ : ∀ x, |x-y| < ρ → A*(ρ^2)^2 ≤ u a x)
    (hd : ∀ t ∈ Ioc a b, ∀ x, |x-y-v*(t-a)| < ρ → AboveHeat ε M u t x) :
    ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ x, travelBump a y v ρ A L t x ≤ u t x := by
  obtain ⟨L,hL⟩ := travelBump_rate hε hρ v M
  by_cases hab : a ≤ b
  · let W := travelBump a y v ρ A L
    have hs : ∀ x, W a x - u a x ≤ 0 := by
      intro x
      refine sub_nonpos.mpr ?_
      rcases le_or_gt (W a x) 0 with h|h
      · exact h.trans (hn a (left_mem_Icc.mpr hab) x)
      have he := travelBump_width hρ h
      simp only [sub_self,mul_zero,sub_zero] at he
      refine le_trans ?_ (h₀ x he)
      simp only [W,travelBump,sub_self,mul_zero,sub_zero,exp_zero,mul_one]
      have hz : max 0 (ρ^2-(x-y)^2) ≤ ρ^2 :=
        max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
      gcongr
    have hw := parabolic_contact (u := fun t x => W t x - u t x) hε
      ((travelBump_cont _ _ _ _ _ _).continuousOn.sub hc) hs
    have hk : ∃ R, ∀ t ∈ Icc a b, ∀ x, 0 < W t x - u t x → |x| ≤ R := by
      refine ⟨ρ + |y| + |v| *(b-a),fun t ht x hx => ?_⟩
      have h := travelBump_width hρ ((hn t ht x).trans_lt (sub_pos.mp hx))
      calc
        |x| = |x-y-v*(t-a)+y+v*(t-a)| := by ring_nf
        _ ≤ |x-y-v*(t-a)| + |y| + |v*(t-a)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by
          rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have := ht.2
          gcongr
    refine ⟨L,fun t ht x => sub_nonpos.mp (hw hk ?_ t ht x)⟩
    intro t ht x hx
    have hp := (hn t (Ioc_subset_Icc_self ht) x).trans_lt (sub_pos.mp hx)
    obtain ⟨p,g,q,B,hu,hB,he⟩ := hd t ht x (travelBump_width hρ hp)
    have h₁ := travelBump_derivatives hp
    refine ⟨_,_,_,B,h₁.sub hu,?_⟩
    have h₂ := hL _ B (A*exp (-L*(t-a))) (travelBump_in hp) hB (by positivity)
    dsimp only at h₂ ⊢
    rw [mul_sub ε,mul_sub B]
    linarith only [h₂,he]
  exact ⟨0,fun _ ht => (hab (ht.1.trans ht.2)).elim⟩

theorem positive_propagation (hε : 0 < ε) (hab : a < b)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (univ : Set ℝ)))
    (hn : ∀ t ∈ Icc a b, ∀ z, 0 ≤ u t z) (hy : 0 < u a y)
    (hρ : 0 < ρ)
    (hd : ∀ t ∈ Ioc a b, ∀ z, |z-y-(x-y)/(b-a)*(t-a)| < ρ → AboveHeat ε M u t z) :
    0 < u b x := by
  have hi : Continuous (u a) := continuousOn_univ.mp (hc.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨left_mem_Icc.mpr hab.le,mem_univ _⟩))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    ((hi.tendsto y).eventually_const_lt (half_lt_self hy))
  let δ := min r ρ
  have hδ : 0 < δ := lt_min hr hρ
  let A := u a y / 2 / (δ^2)^2
  have hA : 0 < A := by unfold A; positivity
  have he : ∀ z, |z-y| < δ → A*(δ^2)^2 ≤ u a z := by
    intro z hz
    rw [show A*(δ^2)^2 = u a y / 2 from div_mul_cancel₀ _ (by positivity)]
    exact (hr' (by rw [Real.dist_eq]; exact hz.trans_le (min_le_left _ _))).le
  obtain ⟨L,hL⟩ := travelBump_below (v := (x-y)/(b-a)) hε hδ hA hc hn he
    (fun t ht z hz => hd t ht z (hz.trans_le (min_le_right _ _)))
  refine lt_of_lt_of_le ?_ (hL b (right_mem_Icc.mpr hab.le) x)
  rw [travelBump,div_mul_cancel₀ _ (sub_pos.mpr hab).ne',sub_self,
    zero_pow (by decide : 2 ≠ 0),sub_zero,max_eq_right (sq_nonneg _)]
  positivity

end PeriodicFronts

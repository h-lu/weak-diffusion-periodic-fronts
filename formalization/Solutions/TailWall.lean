module
public import Solutions.CenteredMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exponential supersolution in physical coordinates

On the left of the centre use the outward coordinate x. The transport
speed cancels from the motion of a wall placed at the centred mass, up
to the small factor twice the exterior density. This avoids differentiating
an inverse profile at the edge of the density range.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε a b t x k J M R₀ : ℝ} {u : ST} {r : ℝ → ℝ} {Y : ℝ → D d}

def tailWall (k J : ℝ) (r : ℝ → ℝ) : ST :=
  fun t x => exp (k * (r t + J - x))

theorem tailWall_contact {v : ℝ} (hr : HasDerivAt r v t) (k J x : ℝ) :
    ContactDerivatives (tailWall k J r) t x (k*v*tailWall k J r t x)
      (fun y => -k*tailWall k J r t y) (k^2*tailWall k J r t x) := by
  have hd : ∀ y, HasDerivAt (tailWall k J r t) (-k*tailWall k J r t y) y := by
    intro y
    exact ((((hasDerivAt_id' y).const_sub (r t+J)).const_mul k).exp).congr_deriv
      (by unfold tailWall; ring)
  refine ⟨?_,Eventually.of_forall hd,((hd x).const_mul (-k)).congr_deriv (by ring)⟩
  exact ((((hr.add_const J).sub_const x).const_mul k).exp).congr_deriv (by unfold tailWall; ring)

theorem ref_wall (hk : 0 < k) (hk' : k ≤ 2) (hJ : 0 ≤ J) (hr : 0 ≤ r t) (x : ℝ) :
    ref (d-x-d) ≤ tailWall k J r t x := by
  rcases le_total x 0 with hx|hx
  · exact (ref_bounds _).2.le.trans (one_le_exp_iff.mpr
      (mul_nonneg hk.le (by linarith)))
  refine (ref_upper _).trans (exp_le_exp.mpr ?_)
  linarith only [mul_nonneg (sub_nonneg.mpr hk') hx,mul_nonneg hk.le (add_nonneg hr hJ)]

theorem wall_contact_far (hk : 0 < k) (hr : 0 ≤ r t) {q : ℝ} (hq : q ≤ 1)
    (h : tailWall k J r t x < q) : J < x := by
  have he := exp_lt_one_iff.mp (show exp (k*(r t+J-x)) < 1 from h.trans_le hq)
  linarith only [neg_of_mul_neg_right he hk.le,hr]

private theorem wall_speed (hε : 0 < ε) (hR : 0 < R₀)
    {q A v : ℝ} (hv : 1 / (4*R₀) ≤ v) (hA : |A| ≤ M)
    (hx : M * R₀^2 / ε < x) (hq : 0 ≤ q) (htail : 4*x*q ≤ R₀) :
    ε*(1/(2*R₀)) + A*(1-2*q) ≤ A + 4*ε*v := by
  have hu : 2*M*q ≤ ε/(2*R₀) := by
    have he := (div_lt_iff₀ hε).mp hx
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ hR
    linarith only [mul_le_mul_of_nonneg_left htail hε.le,
      mul_le_mul_of_nonneg_right he.le hq]
  have hv' : ε/R₀ ≤ 4*ε*v :=
    (show ε/R₀ = 4*ε * (1/(4*R₀)) by field_simp).le.trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  have ha := mul_le_mul_of_nonneg_right ((neg_le_abs A).trans hA) hq
  rw [show ε*(1/(2*R₀)) = (ε/R₀)/2 by ring,
    show ε/(2*R₀) = (ε/R₀)/2 by ring] at *
  linarith only [hu,hv',ha]

theorem HasProfile.exterior_contact (hu : HasProfile ε Y u) (ht : 0 < t) (x : ℝ) :
    let V := -coeff Y t*(1-2*u t (d-x))
    ContactDerivatives (fun t x => u t (d-x)) t x
      (ε*spatialD (spatialD u) t (d-x) + V*(-spatialD u t (d-x)))
      (fun y => -spatialD u t (d-y)) (spatialD (spatialD u) t (d-x)) := by
  refine ⟨(hu.time _ ht _).congr_deriv (by dsimp only [pdeRate]; ring),
    Eventually.of_forall fun y => (hu.dx _ ht _).comp_const_sub d y,?_⟩
  exact (((hu.dxx _ ht _).comp_const_sub d x).fun_neg).congr_deriv (neg_neg _)

theorem HasProfile.wall_bound (hu : HasProfile ε Y u)
    (hc : Centred d u) (hε : 0 < ε) (hM : 0 ≤ M) (hR : 0 < R₀)
    (hm : ∀ t, 0 < t → |coeff Y t| ≤ M) (hb : ∀ t, 0 < t → centredMass Y u t ≤ R₀)
    (ht : 0 < t) (x : ℝ)
    (hx : tailWall (1/(2*R₀)) (M*R₀^2/ε) (centredMass Y u) t x < u t (d-x)) :
    let k := 1/(2*R₀)
    let W := tailWall k (M*R₀^2/ε) (centredMass Y u) t x
    let V := -coeff Y t*(1-2*u t (d-x))
    ε*(k^2*W) + V*(-k*W) ≤ k*(coeff Y t+4*ε*spatialD u t d)*W := by
  have hq := hu.range _ ht (d-x)
  have hf := wall_contact_far (by positivity : 0 < 1/(2*R₀)) (hu.centre_bounds ht).1 hq.2 hx
  have hx' := (show 0 ≤ M*R₀^2/ε by positivity).trans_lt hf
  have hi := (hc.inc _ ht).monotone
  have hs := hu.centre_slope ht hi (hc.half ht) (hc.max _ ht) hR (hb _ ht)
  have he := wall_speed hε hR hs (hm t ht) hf hq.1
    ((hu.centre_tail ht hi hx').trans (hb _ ht))
  let k := 1/(2*R₀)
  let W := tailWall k (M*R₀^2/ε) (centredMass Y u) t x
  have hp : 0 < W := exp_pos _
  have hj := mul_le_mul_of_nonneg_left he (show 0 ≤ k*W by unfold k; positivity)
  dsimp only [k,W] at hj ⊢
  linarith only [hj]

theorem HasProfile.wall_comparison (hu : HasProfile ε Y u) (hr : SpatialRegular u)
    (hc : Centred d u) (hε : 0 < ε) (hM : 0 ≤ M) (hR : 1 ≤ R₀)
    (hm : ∀ t, 0 < t → |coeff Y t| ≤ M) (hb : ∀ t, 0 < t → centredMass Y u t ≤ R₀)
    (hi : UniformTrace u (fun z => ref (z-d))) (ht : 0 < b) (x : ℝ) :
    u b (d-x) ≤ tailWall (1/(2*R₀)) (M*R₀^2/ε) (centredMass Y u) b x := by
  let k := 1/(2*R₀)
  let J := M*R₀^2/ε
  let W := tailWall k J (centredMass Y u)
  let w := fun t x => u t (d-x) - W t x
  have hp : 0 < R₀ := by linarith
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 2 := by unfold k; field_simp; linarith
  have hJ : 0 ≤ J := by unfold J; positivity
  apply sub_nonpos.mp
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  obtain ⟨a,ha,h₀⟩ := (Eventually.and (Ioo_mem_nhdsGT ht :
    ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 b) (hi δ hδ)).exists
  have hw : ∀ z, w a z ≤ δ := by
    intro z
    have he := ref_wall (d := d) hk hk' hJ (hu.centre_bounds ha.1).1 z
    exact (sub_le_sub_left he _).trans ((le_abs_self _).trans (h₀ _))
  have hs : Icc a b ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    fun _ h => ⟨ha.1.trans_le h.1.1,mem_univ _⟩
  have hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ (univ : Set ℝ)) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (((coefficient_cont hu.centre_cont).add continuousOn_const).sub
        continuous_snd.continuousOn))).mono hs
  have hcc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ (univ : Set ℝ)) :=
    (hu.profile.cont.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
      (fun _ h => ⟨(hs h).1,mem_univ _⟩)).sub hW
  have hbnd : ∀ t ∈ Icc a b, ∀ z, w t z ≤ 1 := fun t ht z =>
    (sub_le_self _ (show 0 ≤ W t z from (exp_pos _).le)).trans
      (hu.range _ (ha.1.trans_le ht.1) _).2
  suffices h : ∀ t ∈ Icc a b, ∀ z, w t z ≤ δ + 0*(t-a) by
    simpa only [zero_mul,add_zero] using! h b (right_mem_Icc.mpr ha.2.le) x
  refine parabolic_upper hε hM hδ.le le_rfl hcc hbnd hw ?_
  intro t ht z hw'
  have ht' := ha.1.trans ht.1
  have hd := hu.centre_deriv hr ht' (hc.half ht')
  have hg := hu.wall_bound hc hε hM hp hm hb ht' z (sub_pos.mp hw')
  let V := -coeff Y t*(1-2*u t (d-z))
  refine ⟨_,_,_,V,(hu.exterior_contact ht' z).sub (tailWall_contact hd k J z),?_,?_⟩
  · rw [show V = _ from rfl,abs_mul,abs_neg]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hm t ht')
    have hq := hu.range _ ht' (d-z)
    exact abs_le.mpr ⟨by linarith [hq.1,hq.2],by linarith [hq.1,hq.2]⟩
  dsimp only [V,k,J] at hg ⊢
  linarith only [hg]

theorem Plan.Prescribed.exp_tail {E : ℝ → ℝ} (h : Prescribed ε E Y)
    (hε : 0 < ε) (hi : density (Y 0) =ᵐ[volume] (fun z => ref (z-d)))
    (hM : 0 < M) (hb : ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M ∧ observe (Y t) ≤ M) :
    ∃ k B : ℝ, 0 < k ∧ 0 < B ∧ ∀ t, 0 < t → ∀ x,
      scalarN ε Y t (d-x) ≤ B*exp (-k*x) ∧ 1 - scalarN ε Y t (d+x) ≤ B*exp (-k*x) := by
  let R₀ := 1+M+4*|d|
  let J := (7*M)*R₀^2/ε
  let k := 1/(2*R₀)
  have hR : 1 ≤ R₀ := by unfold R₀; linarith [abs_nonneg d]
  have hk : 0 < k := by unfold k R₀; positivity
  have hu := h.hasProfile hε
  have hc := h.centred hε hi
  have hm : ∀ t, 0 < t → |coeff Y t| ≤ 7*M := by
    intro t ht
    rw [coeff,F,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 7)]
    exact mul_le_mul_of_nonneg_left (hb _ ht.le).1 (by norm_num)
  have hr : ∀ t, 0 < t → centredMass Y (scalarN ε Y) t ≤ R₀ := by
    intro t ht
    unfold R₀
    linarith only [(abs_le.mp (hu.centre_bounds ht).2).2,(hb _ ht.le).2]
  refine ⟨k,exp (k*(R₀+J)),hk,exp_pos _,fun t ht x => ?_⟩
  rw [← hc.symm t ht x,and_self,← exp_add]
  refine (hu.wall_comparison (h.regular hε) hc hε (by positivity : 0 ≤ 7*M) hR hm hr
    (h.ref_traces hε hi).1 ht x).trans (exp_le_exp.mpr ?_)
  change k*(centredMass Y (scalarN ε Y) t+J-x) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (hr _ ht) hk.le]

end PeriodicFronts

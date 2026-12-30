module
public import Solutions.ScalarRoots
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The outer branches and the two arrival sections

No differentiability is required at the folds. The two travel times per unit
observation are separately monotone, in opposite directions.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false

theorem band_order : sLow < sHigh := threshold_order.2.1.trans threshold_order.2.2

theorem outer_signs : eL < 0 ∧ 0 < eR := by
  have h : √10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < √10 := by positivity
  unfold eL eR
  constructor <;> field_simp <;> linarith

theorem R_deriv (x : ℝ) :
    HasDerivAt R (3 - 30 * (x + 3/50)^2) x := by
  have h := (hasDerivAt_id' x).add_const (3/50)
  apply (((h.const_mul 3).const_add (29/10)).fun_sub ((h.fun_pow 3).const_mul 10)).congr_deriv
  ring

theorem continuous_R : Continuous R :=
  continuous_iff_continuousAt.mpr fun x => (R_deriv x).continuousAt

theorem R_slope {x : ℝ} (h : x < eL ∨ eR < x) : deriv R x < 0 := by
  rw [(R_deriv _).deriv]
  have hp : 0 < √10 := by positivity
  have he : (1 / √10)^2 = 1 / 10 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  unfold eL eR at h
  have hs : (1 / √10)^2 < (x + 3/50)^2 := by
    rcases h with h|h
    · nlinarith [mul_pos (show 0 < -(x+3/50)-1/√10 by linarith)
        (show 0 < -(x+3/50)+1/√10 by linarith [show 0 < 1/√10 by positivity])]
    · exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  linarith

theorem R_left : StrictAntiOn R (Iic eL) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _) continuous_R.continuousOn
  rw [interior_Iic]
  exact fun _ hx => R_slope (.inl hx)

theorem R_right : StrictAntiOn R (Ici eR) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) continuous_R.continuousOn
  rw [interior_Ici]
  exact fun _ hx => R_slope (.inr hx)

private theorem continuous_section {a b : ℝ} (hi : InjOn R (Icc a b))
    {f : ℝ → ℝ} (h : ∀ s ∈ band, f s ∈ Icc a b ∧ R (f s) = s) :
    ContinuousOn f band := by
  let g : band → Icc a b := fun s => ⟨f s, (h _ s.2).1⟩
  have he := ((continuousOn_iff_continuous_domRestrict.mp
    (continuous_R.continuousOn (s := Icc a b))).isClosedEmbedding
      (injOn_iff_injective.mp hi)).isEmbedding
  have hg : Continuous g := by
    rw [he.continuous_iff, show (Icc a b).domRestrict R ∘ g = (Subtype.val : band → ℝ) from
      funext fun s => (h _ s.2).2]
    exact continuous_subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)

theorem scalar_outer : ∃ m p : ℝ → ℝ, Outer m p ∧
    m sHigh = -(3/50) - 2/√10 ∧ p sLow = -(3/50) + 2/√10 := by
  have hp : 0 < √10 := by positivity
  have hs : (√10)^2 = 10 := Real.sq_sqrt (by norm_num)
  let l := -(3/50) - 2/√10
  let r := -(3/50) + 2/√10
  have hl : l ≤ eL := by unfold l eL; field_simp; linarith
  have hr : eR ≤ r := by unfold r eR; field_simp; linarith
  have el : R l = sHigh := by
    rw [fold_values.2.1]
    unfold R l
    field_simp
    ring_nf
    rw [hs]
    ring
  have er : R r = sLow := by
    rw [fold_values.1]
    unfold R r
    field_simp
    ring_nf
    rw [hs]
    ring
  have Hm : ∀ s ∈ band, ∃ x ∈ Icc l eL, R x = s := by
    intro s hs'
    exact intermediate_value_Icc' hl continuous_R.continuousOn
      (show s ∈ Icc (R eL) (R l) by rw [el]; exact hs')
  have Hp : ∀ s ∈ band, ∃ x ∈ Icc eR r, R x = s := by
    intro s hs'
    exact intermediate_value_Icc' hr continuous_R.continuousOn
      (show s ∈ Icc (R r) (R eR) by rw [er]; exact hs')
  choose! m hm hm' using Hm
  choose! p hq hq' using Hp
  have mi : InjOn R (Icc l eL) := R_left.injOn.mono Icc_subset_Iic_self
  have pi : InjOn R (Icc eR r) := R_right.injOn.mono Icc_subset_Ici_self
  have bh : sHigh ∈ band := right_mem_Icc.mpr band_order.le
  have bl : sLow ∈ band := left_mem_Icc.mpr band_order.le
  exact ⟨m, p, ⟨continuous_section mi (fun s h => ⟨hm s h,hm' s h⟩),
    continuous_section pi (fun s h => ⟨hq s h,hq' s h⟩),
    fun s h => ⟨hm' s h,(hm s h).2,hq' s h,(hq s h).1⟩⟩,
    mi (hm _ bh) (left_mem_Icc.mpr hl) ((hm' _ bh).trans el.symm),
    pi (hq _ bl) (right_mem_Icc.mpr hr) ((hq' _ bl).trans er.symm)⟩

variable {m p : ℝ → ℝ}

theorem Outer.signs (h : Outer m p) {s : ℝ} (hs : s ∈ band) :
    F (m s) < 0 ∧ 0 < F (p s) := by
  obtain ⟨_,hl,_,hr⟩ := h.2.2 s hs
  unfold F
  constructor <;> linarith [outer_signs.1,outer_signs.2]

theorem Outer.monotone (h : Outer m p) : StrictAntiOn m band ∧ StrictAntiOn p band := by
  constructor <;> intro a ha b hb hab
  · apply (R_left.lt_iff_gt (h.2.2 a ha).2.1 (h.2.2 b hb).2.1).mp
    rwa [(h.2.2 a ha).1, (h.2.2 b hb).1]
  · apply (R_right.lt_iff_gt (h.2.2 a ha).2.2.2 (h.2.2 b hb).2.2.2).mp
    rwa [(h.2.2 a ha).2.2.1, (h.2.2 b hb).2.2.1]

theorem Outer.unique (h : Outer m p) {m' p' : ℝ → ℝ} (h' : Outer m' p') :
    EqOn m m' band ∧ EqOn p p' band := by
  exact ⟨fun s hs => R_left.injOn (h.2.2 s hs).2.1 (h'.2.2 s hs).2.1
    ((h.2.2 s hs).1.trans (h'.2.2 s hs).1.symm),
    fun s hs => R_right.injOn (h.2.2 s hs).2.2.2 (h'.2.2 s hs).2.2.2
      ((h.2.2 s hs).2.2.1.trans (h'.2.2 s hs).2.2.1.symm)⟩

theorem Outer.continuous_speed (h : Outer m p) : ContinuousOn (speedSum m p) band :=
  (continuousOn_const.div (continuousOn_const.mul h.1).abs
    fun _ hs => abs_ne_zero.mpr (h.signs hs).1.ne).add
  (continuousOn_const.div (continuousOn_const.mul h.2.1) fun _ hs => (h.signs hs).2.ne')

theorem Outer.positive_speed (h : Outer m p) {s : ℝ} (hs : s ∈ band) :
    0 < speedSum m p s :=
  add_pos (one_div_pos.mpr (abs_pos.mpr (h.signs hs).1.ne))
    (one_div_pos.mpr (h.signs hs).2)

private theorem integrable_diff {f g : ℝ → ℝ} (hf : MonotoneOn f band)
    (hg : MonotoneOn g band) : IntegrableOn (deriv (fun x => f x - g x)) band := by
  have hi : ∀ u : ℝ → ℝ, MonotoneOn u band → IntegrableOn (deriv u) band := by
    intro u hu
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le band_order.le).mp
    apply MonotoneOn.intervalIntegrable_deriv
    rw [uIcc_of_le band_order.le]
    exact hu
  apply ((hi _ hf).sub (hi _ hg)).congr
  rw [band, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableWithinAt_of_mem,
    ae_restrict_of_ae hg.ae_differentiableWithinAt_of_mem,
    ae_restrict_mem measurableSet_Ioo] with x hx hy h
  have hb : band ∈ 𝓝 x := Icc_mem_nhds h.1 h.2
  have hx' := (hx (Ioo_subset_Icc_self h)).differentiableAt hb
  have hy' := (hy (Ioo_subset_Icc_self h)).differentiableAt hb
  exact (hx'.hasDerivAt.fun_sub hy'.hasDerivAt).deriv.symm

theorem Outer.speed_deriv (h : Outer m p) : IntegrableOn (deriv (speedSum m p)) band := by
  have hl : AntitoneOn (fun s => 1 / |F (m s)|) band := by
    intro a ha b hb hab
    apply one_div_le_one_div_of_le (abs_pos.mpr (h.signs ha).1.ne)
    rw [abs_of_neg (h.signs ha).1, abs_of_neg (h.signs hb).1]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (h.monotone.1.antitoneOn ha hb hab) (by norm_num))
  have hr : MonotoneOn (fun s => 1 / F (p s)) band := by
    intro a ha b hb hab
    apply one_div_le_one_div_of_le (h.signs hb).2
    exact mul_le_mul_of_nonneg_left (h.monotone.2.antitoneOn ha hb hab) (by norm_num)
  rw [show speedSum m p = (fun s => 1 / F (p s) - -(1 / |F (m s)|)) by
    funext s
    rw [speedSum, sub_neg_eq_add, add_comm]]
  exact integrable_diff hr hl.neg

theorem branch_goal : BranchGoal := by
  obtain ⟨m,p,h,hm,hp⟩ := scalar_outer
  refine ⟨m,p,h,?_,?_,?_,?_,fun _ hs => h.signs hs,h.speed_deriv⟩
  all_goals
    have hq : 0 < √10 := by positivity
    simp only [hm, hp, jMinus, jPlus, eL, eR]
    field_simp
    linarith

end PeriodicFronts

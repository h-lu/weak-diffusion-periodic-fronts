module
public import Solutions.ScalarOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict L¹ contraction at equal signed mass

Start a third trajectory at the pointwise maximum. Its signed excess differs
by exactly half of the initial distance. Its two nonnegative differences
become strictly positive everywhere, so the triangle bound is strict.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d e ε t a b : ℝ} {E : ℝ → ℝ}
  {Y Z : ℝ → D d} {W : ℝ → D e}

theorem mass_gap (p : D e) (q : D d) :
    Integrable (fun x => density p x - density q x) ∧
    (∫ x, density p x - density q x) = d-e := by
  have he : (fun x => density p x - density q x) =
      (fun x => (density p x - step x) - (density q x - step x)) := by
    funext x; ring
  rw [he]
  exact ⟨(excess_integrable p).sub (excess_integrable q), by
    rw [integral_sub (excess_integrable p) (excess_integrable q),signed_mass,signed_mass]; ring⟩

theorem mass_gap_lt (p : D e) (q : D d) (he : e < d) :
    ¬ density p ≤ᵐ[volume] density q := by
  intro h
  have hh := integral_nonpos_of_ae (show (fun x => density p x - density q x) ≤ᵐ[volume] 0
    from h.mono fun x hx => sub_nonpos.mpr hx)
  rw [(mass_gap p q).2] at hh
  linarith

theorem Plan.Prescribed.strict_order (hu : Prescribed ε E Y) (hv : Prescribed ε E W)
    (hε : 0 < ε) (he : e < d) (hi : density (Y 0) ≤ᵐ[volume] density (W 0))
    (ht : 0 < t) (x : ℝ) : scalarN ε Y t x < scalarN ε W t x := by
  have hs := half_pos ht
  obtain ⟨y,hy⟩ : ∃ y, scalarN ε Y (t/2) y < scalarN ε W (t/2) y := by
    by_contra! h
    apply mass_gap_lt (W (t/2)) (Y (t/2)) he
    filter_upwards [hu.version hε hs,hv.version hε hs] with z hz hz'
    rw [← hz,← hz']
    exact h z
  exact (hu.equation hε).lt (hv.equation hε) hε (continuousOn_const.mul hu.field_cont)
    hs (half_lt_self ht) (fun _ hr => hu.order hv hε hi (hs.trans_le hr.1)) hy x

theorem same_field_dist (p q : D d) (h : field p = field q) :
    dist p q = ∫ z, |density p z - density q z| := by
  rw [dist_data,h,sub_self,abs_zero,add_zero]

theorem upper_datum (p q : D d) (h : field p = field q) :
    ∃ w : D (d - dist p q / 2), field w = field p ∧
      density p ≤ᵐ[volume] density w ∧ density q ≤ᵐ[volume] density w := by
  let f := fun x => max (density p x) (density q x)
  have he : (fun x => f x - step x) = (fun x =>
      ((density p x - step x) + (density q x - step x) + |density p x - density q x|)/2) := by
    funext x
    unfold f
    rcases le_total (density p x) (density q x) with hx|hx
    · rw [max_eq_right hx, abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
    rw [max_eq_left hx,abs_of_nonneg (sub_nonneg.mpr hx)]
    ring
  have hr : ∀ᵐ x : ℝ, f x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [data_range p,data_range q] with x hp hq
    exact ⟨hp.1.trans (le_max_left _ _),max_le hp.2 hq.2⟩
  have hi : Integrable (fun x => density p x - step x + (density q x - step x)) :=
    (excess_integrable p).add (excess_integrable q)
  have hj := (difference_integrable p q).abs
  have hk : Integrable (fun x => f x - step x) := by
    rw [he]
    exact (hi.add hj).div_const _
  have hm : (∫ x, f x - step x) = -(d - dist p q/2) := by
    rw [he,integral_div,integral_add hi hj,integral_add (excess_integrable p) (excess_integrable q),
      signed_mass,signed_mass,same_field_dist _ _ h]
    ring
  obtain ⟨w,hw,hf⟩ := (data_iff (d := d - dist p q/2) f (field p)).mpr ⟨hr,hk,hm⟩
  exact ⟨w,hf,hw.mono (fun _ h' => (le_max_left _ _).trans h'.ge),
    hw.mono (fun _ h' => (le_max_right _ _).trans h'.ge)⟩

theorem integral_pos_ae {f : ℝ → ℝ} (hi : Integrable f) (hf : ∀ᵐ x, 0 < f x) :
    0 < ∫ x, f x := by
  have hn : 0 ≤ᵐ[volume] f := hf.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  obtain ⟨x,hx,hx'⟩ := (hf.and hz).exists
  exact hx.ne' hx'

theorem strict_overlap (w : D e) (p q : D d) (h : field p = field q)
    (hp : ∀ᵐ z, density p z < density w z) (hq : ∀ᵐ z, density q z < density w z) :
    dist p q < 2 * (d-e) := by
  obtain ⟨h₁,h₁'⟩ := mass_gap w p
  obtain ⟨h₂,h₂'⟩ := mass_gap w q
  have h₃ := (difference_integrable p q).abs
  have hn : ∀ᵐ z, 0 < (density w z - density p z + (density w z - density q z)) -
      |density p z - density q z| := by
    filter_upwards [hp,hq] with z hz hz'
    exact sub_pos.mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hi := integral_pos_ae ((h₁.add h₂).sub h₃) hn
  rw [integral_sub' (h₁.add h₂) h₃, integral_add' h₁ h₂, h₁', h₂', ← same_field_dist p q h] at hi
  linarith

theorem Plan.Prescribed.dist_lt (hu : Prescribed ε E Y) (hv : Prescribed ε E Z)
    (hε : 0 < ε) (h : Y 0 ≠ Z 0) (ht : 0 < t) :
    dist (Y t) (Z t) < dist (Y 0) (Z 0) := by
  have hf : ∀ r, 0 ≤ r → field (Y r) = field (Z r) :=
    fun _ hr => (hu.2.1 _ hr).trans (hv.2.1 _ hr).symm
  obtain ⟨w,hw,hy,hz⟩ := upper_datum (Y 0) (Z 0) (hf 0 le_rfl)
  obtain ⟨W,hW,h₀⟩ := prescribed_exists hε hu.field_cont w (hw.trans (hu.2.1 0 le_rfl))
  have he : d - dist (Y 0) (Z 0)/2 < d := sub_lt_self _ (half_pos (dist_pos.mpr h))
  rw [← h₀] at hy hz
  have hy' : ∀ᵐ z, density (Y t) z < density (W t) z := by
    filter_upwards [hu.version hε ht,hW.version hε ht] with z ha hb
    rw [← ha,← hb]
    exact hu.strict_order hW hε he hy ht z
  have hz' : ∀ᵐ z, density (Z t) z < density (W t) z := by
    filter_upwards [hv.version hε ht,hW.version hε ht] with z ha hb
    rw [← ha,← hb]
    exact hv.strict_order hW hε he hz ht z
  exact (strict_overlap (W t) (Y t) (Z t) (hf t ht.le) hy' hz').trans_eq (by ring)

theorem Plan.Prescribed.contraction (hu : Prescribed ε E Y) (hv : Prescribed ε E Z)
    (hε : 0 < ε) (ha : 0 ≤ a) (hb : a < b) :
    dist (Y b) (Z b) ≤ dist (Y a) (Z a) ∧
    (Y a ≠ Z a → dist (Y b) (Z b) < dist (Y a) (Z a)) := by
  have hy := hu.restart hε ha
  have hz := hv.restart hε ha
  by_cases h : Y a = Z a
  · have he := hy.unique hz hε (by simpa using h) (mem_Ici.mpr (sub_nonneg.mpr hb.le))
    simp only [add_sub_cancel] at he
    simp [he,h]
  have h' := hy.dist_lt hz hε (by simpa using h) (sub_pos.mpr hb)
  simp only [add_zero,add_sub_cancel] at h'
  exact ⟨h'.le,fun _ => h'⟩

end PeriodicFronts

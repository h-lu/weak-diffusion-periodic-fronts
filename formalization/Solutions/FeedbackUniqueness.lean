module
public import Solutions.PrimitiveEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness for all classical histories with the physical trace

At a positive maximum of a discounted field difference the current
difference controls the entire preceding history. The primitive estimate
therefore bounds the current observation difference. This argument does
not presume that a competing classical solution is already mild.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η T C t : ℝ} {Y Z : ℝ → D d} {u v : ST} {f : ℝ → ℝ}

theorem no_growth_at_records (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hc : ContinuousOn f (Icc 0 T)) (h₀ : f 0 = 0)
    (hd : ∀ t ∈ Ioc 0 T, (∀ r ∈ Icc 0 t, |f r| ≤ |f t|) →
      ∃ p : ℝ, HasDerivAt f p t ∧ |p| ≤ C * |f t|) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  let L := C+1
  have hL : 0 < L := by unfold L; positivity
  let g := fun t => f t * exp (-L*t)
  have hg : ContinuousOn g (Icc 0 T) :=
    hc.mul ((continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hg.abs
  intro t ht
  by_contra hnt
  have hp : 0 < |g s| :=
    (abs_pos.mpr (mul_ne_zero hnt (exp_pos _).ne')).trans_le (hm ht)
  have hs' : 0 < s := hs.1.lt_of_ne (by rintro rfl; simp [g,h₀] at hp)
  have hb : ∀ r ∈ Icc 0 s, |g r| ≤ |g s| :=
    fun _ hr => hm (Icc_subset_Icc_right hs.2 hr)
  have hrec : ∀ r ∈ Icc 0 s, |f r| ≤ |f s| := by
    intro r hr
    have hx := hb r hr
    simp only [g,abs_mul,abs_of_pos (exp_pos _)] at hx
    apply le_of_mul_le_mul_right _ (exp_pos (-L*s))
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr hL.le))) (abs_nonneg _)).trans hx
  obtain ⟨p,hp',hbd⟩ := hd s ⟨hs',hs.2⟩ hrec
  have he : HasDerivAt g ((p - L*f s) * exp (-L*s)) s :=
    (hp'.mul (((hasDerivAt_id' s).const_mul (-L)).exp)).congr_deriv (by ring)
  have hn : f s ≠ 0 := fun h => by simp [g,h] at hp
  rcases lt_or_gt_of_ne hn with h|h
  · have hneg : g s < 0 := mul_neg_of_neg_of_pos h (exp_pos _)
    have h₁ := deriv_left_sign hs' he.neg.hasDerivWithinAt fun r hr =>
      ((neg_le_abs _).trans (hb r hr)).trans (abs_of_neg hneg).le
    rw [abs_of_neg h] at hbd
    have hv : 0 < p - L*f s := by unfold L; linarith [(abs_le.mp hbd).1]
    exact (neg_neg_of_pos (mul_pos hv (exp_pos _))).not_ge h₁
  have hpos : 0 < g s := mul_pos h (exp_pos _)
  have h₁ := deriv_left_sign hs' he.hasDerivWithinAt fun r hr =>
    ((le_abs_self _).trans (hb r hr)).trans (abs_of_pos hpos).le
  rw [abs_of_pos h] at hbd
  have hv : p - L*f s < 0 := by unfold L; linarith [(abs_le.mp hbd).2]
  exact (mul_neg_of_neg_of_pos hv (exp_pos _)).not_ge h₁

theorem HasProfile.field_unique (hu : HasProfile ε Y u) (hv : HasProfile ε Z v)
    (hy : FollowsField η Y) (hz : FollowsField η Z)
    (hε : 0 < ε) (hη : 0 < η) (h₀ : Y 0 = Z 0) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, field (Y t) = field (Z t) := by
  have h₁ := (continuous_field d).comp_continuousOn
    (hu.path.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))
  have h₂ := (continuous_field d).comp_continuousOn
    (hv.path.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂
  let L := 3 + 30 * (max M N + 1)^2
  let C := beta * (L+56*T) / η
  have hC : 0 ≤ C := by unfold C beta L; positivity
  suffices hf : ∀ t ∈ Icc 0 T, field (Y t) - field (Z t) = 0 from
    fun t ht => sub_eq_zero.mp (hf t ht)
  refine no_growth_at_records hT hC (h₁.sub h₂) (by simp [h₀]) ?_
  intro t ht hk
  refine ⟨_,(hy t ht.1).fun_sub (hz t ht.1),?_⟩
  have he := hu.observe_estimate hv hε le_rfl ht.1 (abs_nonneg _) hk
  rw [h₀,dist_self,zero_add,sub_zero] at he
  let D := |field (Y t) - field (Z t)|
  have ho : |observe (Y t) - observe (Z t)| ≤ 56*T*D := by
    have hd : 0 ≤ D := abs_nonneg _
    exact he.trans (by unfold D; linarith only [mul_le_mul_of_nonneg_right ht.2 hd])
  have hr : |R (field (Y t)) - R (field (Z t))| ≤ L*D := by
    have ht' := Ioc_subset_Icc_self ht
    exact R_lip (M := max M N)
      (by rw [← Real.norm_eq_abs]; exact (hM t ht').trans (le_max_left _ _))
      (by rw [← Real.norm_eq_abs]; exact (hN t ht').trans (le_max_right _ _))
  unfold C feedback
  rw [← sub_div, ← mul_sub,sub_sub_sub_comm,abs_div,abs_mul,abs_of_pos hη,
    abs_of_pos (show 0 < beta by norm_num [beta]),div_mul_eq_mul_div,mul_assoc,add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add hr ho)) (by norm_num [beta])) hη.le

theorem HasProfile.unique (hu : HasProfile ε Y u) (hv : HasProfile ε Z v)
    (hy : FollowsField η Y) (hz : FollowsField η Z)
    (hε : 0 < ε) (hη : 0 < η) (h₀ : Y 0 = Z 0) :
    EqOn Y Z (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · rwa [← h]
  exact hu.eq_of_field hv hε le_rfl h h₀ (hu.field_unique hv hy hz hε hη h₀ h.le)

end PeriodicFronts

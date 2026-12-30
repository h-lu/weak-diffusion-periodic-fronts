module
public import Solutions.Rectangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orientation of a passage and the two physical observation estimates

The sign change for the second passage reverses both scalar coordinates.
Time is always forward. The constant in the short-time modulus is obtained
by comparing against the ramp with inverse length 1/ε.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Real Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η τ a b ρ k H : ℝ} {K : Set (X d)} {Y : ℝ → X d}

def reverseR (x : ℝ) := -R (-x)

structure LegLaws (ε η τ : ℝ) (G E s : ℝ → ℝ) : Prop where
  visc : 0 < ε
  relax : 0 < η
  field : ∀ t : ℝ, τ ≤ t → HasDerivAt E (beta*(G (E t)-s t)/η) t
  sensor : ContinuousOn s (Ici τ)
  modulus : ∀ a b : ℝ, τ ≤ a → a ≤ b → |s b-s a| ≤ 15*(b-a)+4*ε
  compress : ∀ a b : ℝ, τ ≤ a → a ≤ b → ∀ k : ℝ, 0 < k →
    (∀ t ∈ Icc a b, E t ≤ -k) → s b-s a ≤ ε/k

theorem rate_lower {f : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v : ℝ, HasDerivAt f v t ∧ H ≤ v) :
    H*(b-a) ≤ f b-f a := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hab hc (fun t ht =>
    (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨v,hv,hl⟩ := hd t ht
  rw [hv.deriv] at he
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp (hl.trans_eq he)

theorem rate_upper {f : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v : ℝ, HasDerivAt f v t ∧ v ≤ H) :
    f b-f a ≤ H*(b-a) := by
  have hh : -H*(b-a) ≤ -f b - -f a :=
    rate_lower hab hc.neg fun t ht =>
      ⟨_,(hd t ht).choose_spec.1.neg,neg_le_neg (hd t ht).choose_spec.2⟩
  linarith

theorem ClassicalOn.compression (h : ClassicalOn ε η univ Y) (hε : 0 < ε) (hη : 0 < η)
    (hab : a ≤ b) {L : ℝ} (hk : 0 < k) (hL : 0 ≤ L)
    (hf : ∀ t ∈ Icc a b, F (electric Y t) + ε*k ≤ 4*L) :
    sensor Y b - sensor Y a ≤ 4 * (log 2/k + L*(b-a)) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rcases hab.eq_or_lt with rfl|hab
  · simp only [sub_self,mul_zero,add_zero]
    positivity
  have hu := evolveN_hasProfile hε hη (base (Y a))
  have he (t : ℝ) (ht : 0 ≤ t) : evolveD hε hη (base (Y a)) t = base (Y (a+t)) := by
    rcases ht.eq_or_lt with rfl|ht
    · rw [evolveD_zero,add_zero]
    rw [← evolveX_base hε hη _ ht,evolveX_complete hε hη h _ ht.le]
  have hh := hu.compress (evolveN_regular hε hη _) hε le_rfl (sub_pos.mpr hab) hk hL
    (fun t ht => by rw [coeff,he _ ht.1]; exact hf _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  rwa [he _ (sub_nonneg.mpr hab.le),add_sub_cancel,evolveD_zero,sub_zero] at hh

theorem Plan.CompleteIn.physical_modulus (h : CompleteIn ε η K Y) (hε : 0 < ε)
    (hη : 0 < η) (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, electric Y t ∈ Icc (-2) 2) :
    |sensor Y b - sensor Y a| ≤ 15*(b-a) + 4*ε := by
  rw [abs_le]
  constructor
  · rcases hab.eq_or_lt with rfl|hab
    · linarith
    have hi : -14*(b-a) ≤ sensor Y b - sensor Y a := by
      refine rate_lower hab h.1.sensor_cont.continuousOn ?_
      intro t ht
      obtain ⟨u,P,hu,hP,hd⟩ := h.sensor_rate hε hη t
      refine ⟨_,hd,?_⟩
      unfold F
      linarith only [hu.2,hP,mul_le_mul_of_nonneg_left (hf t (Ioo_subset_Icc_self ht)).1 hu.1.le]
    linarith
  have hh := h.1.compression hε hη hab (inv_pos.mpr hε)
    (show (0:ℝ) ≤ 15/4 by norm_num) (fun t ht => by
      rw [F,mul_inv_cancel₀ hε.ne']; linarith [(hf _ ht).2])
  rw [div_inv_eq_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2)) hε.le]

theorem Plan.CompleteIn.leg_left (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η)
    (hs : Slab K ρ) (τ : ℝ) : LegLaws ε η τ R (electric Y) (sensor Y) := by
  refine ⟨hε,hη,fun _ _ => h.1.field_deriv _,h.1.sensor_cont.continuousOn,
    fun _ _ _ hab => h.physical_modulus hε hη hab (fun t _ => hs.field _ (h.2 t).1),?_⟩
  intro a b _ hab k hk hf
  have hh := h.1.compression hε hη hab (show 0 < 7*k/ε by positivity) (le_refl 0)
    (fun t ht => by rw [F,mul_div_cancel₀ _ hε.ne']; linarith [hf _ ht])
  refine hh.trans ?_
  rw [zero_mul,add_zero,div_div_eq_mul_div]
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem Plan.CompleteIn.leg_right (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η)
    (hs : Slab K ρ) (τ : ℝ) : LegLaws ε η τ reverseR (-(electric Y)) (-(sensor Y)) := by
  refine ⟨hε,hη,fun t _ => (h.1.field_deriv t).neg.congr_deriv ?_,
    h.1.sensor_cont.neg.continuousOn,?_,?_⟩
  · simp only [reverseR,Pi.neg_apply,neg_neg]
    ring
  · intro a b _ hab
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    exact h.physical_modulus hε hη hab (fun t _ => hs.field _ (h.2 t).1)
  intro a b _ hab k hk hf
  refine le_trans (b := 0) ?_ (div_pos hε hk).le
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,sub_nonpos]
  rcases hab.eq_or_lt with rfl|hab
  · exact le_rfl
  have hl : 0*(b-a) ≤ sensor Y b - sensor Y a := by
    refine rate_lower hab h.1.sensor_cont.continuousOn fun t ht => ?_
    have he : 0 ≤ electric Y t := hk.le.trans (neg_le_neg_iff.mp (hf _ (Ioo_subset_Icc_self ht)))
    exact ⟨_,(h.sensor_diff hε hη t).hasDerivAt,(h.sensor_pos hε hη he).le⟩
  linarith

end PeriodicFronts

module
public import Solutions.TailWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided comparison between distinct mass slices
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d e m ε t M : ℝ} {E : ℝ → ℝ} {Y : ℝ → D d} {Z : ℝ → D e}

def surplus (p : D d) (q : D e) (z : ℝ) := max (density p z - density q z) 0

def positiveMass (p : D d) (q : D e) := ∫ z, surplus p q z

theorem surplus_integrable (p : D d) (q : D e) : Integrable (surplus p q) :=
  (mass_gap p q).1.sup (integrable_zero _ _ _)

theorem surplus_nonneg (p : D d) (q : D e) (z : ℝ) : 0 ≤ surplus p q z := le_max_right _ _

theorem positiveMass_nonneg (p : D d) (q : D e) : 0 ≤ positiveMass p q :=
  integral_nonneg (surplus_nonneg _ _)

theorem datum_union (p : D d) (q : D e) :
    ∃ w : D (e-positiveMass p q), field w = field p ∧
      density p ≤ᵐ[volume] density w ∧ density q ≤ᵐ[volume] density w := by
  let f := fun z => max (density p z) (density q z)
  have hf : ∀ᵐ z : ℝ, f z ∈ Icc (0:ℝ) 1 := by
    filter_upwards [data_range p,data_range q] with z hp hq
    exact ⟨hp.1.trans (le_max_left _ _),max_le hp.2 hq.2⟩
  have he : (fun z => f z - step z) =
      fun z => surplus p q z + (density q z - step z) := by
    funext z
    unfold f surplus
    rcases le_total (density p z) (density q z) with h|h
    · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),zero_add]
    rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  have hi : Integrable (fun z => f z - step z) := by
    rw [he]
    exact (surplus_integrable p q).add (excess_integrable q)
  have hm : (∫ z, f z - step z) = -(e-positiveMass p q) := by
    rw [he,integral_add (surplus_integrable p q) (excess_integrable q),signed_mass,positiveMass]
    ring
  obtain ⟨w,hw,hh⟩ := (data_iff (d := e-positiveMass p q) _ (field p)).mpr ⟨hf,hi,hm⟩
  exact ⟨w,hh,hw.mono (fun _ hz => (le_max_left _ _).trans hz.ge),
    hw.mono (fun _ hz => (le_max_right _ _).trans hz.ge)⟩

theorem positiveMass_bound (p : D d) (q : D e) (w : D m)
    (hp : density p ≤ᵐ[volume] density w) (hq : density q ≤ᵐ[volume] density w) :
    positiveMass p q ≤ e-m := by
  rw [← (mass_gap w q).2]
  refine integral_mono_ae (surplus_integrable p q) (mass_gap w q).1 ?_
  filter_upwards [hp,hq] with z hz hz'
  exact max_le (sub_le_sub hz le_rfl) (sub_nonneg.mpr hz')

theorem Plan.Prescribed.order_ae (hy : Prescribed ε E Y) (hz : Prescribed ε E Z)
    (hε : 0 < ε) (hi : density (Y 0) ≤ᵐ[volume] density (Z 0)) (ht : 0 ≤ t) :
    density (Y t) ≤ᵐ[volume] density (Z t) := by
  rcases ht.eq_or_lt with ht|ht
  · rwa [← ht]
  filter_upwards [hy.version hε ht,hz.version hε ht] with x hx hx'
  rw [← hx,← hx']
  exact hy.order hz hε hi ht x

theorem Plan.Prescribed.positiveMass_le (hy : Prescribed ε E Y) (hz : Prescribed ε E Z)
    (hε : 0 < ε) (ht : 0 ≤ t) : positiveMass (Y t) (Z t) ≤ positiveMass (Y 0) (Z 0) := by
  obtain ⟨w,hw,h₁,h₂⟩ := datum_union (Y 0) (Z 0)
  obtain ⟨W,hW,he⟩ := prescribed_exists hε hy.field_cont w (hw.trans (hy.2.1 _ le_rfl))
  rw [← he] at h₁ h₂
  exact (positiveMass_bound _ _ (W t) (hy.order_ae hW hε h₁ ht)
    (hz.order_ae hW hε h₂ ht)).trans_eq (sub_sub_cancel _ _)

theorem observe_gap_le (p : D d) (q : D e) : observe p - observe q ≤ 4 * positiveMass p q := by
  rw [observe,observe,← mul_sub,← integral_sub (observe_integrable p) (observe_integrable q)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (setIntegral_mono_on (mass_gap p q).1.integrableOn (surplus_integrable p q).integrableOn
    measurableSet_Iio (fun _ _ => le_max_left _ _)).trans
    (setIntegral_le_integral (surplus_integrable p q) (Eventually.of_forall (surplus_nonneg p q)))

theorem Plan.Prescribed.transfer_bound (hy : Prescribed ε E Y) (hz : Prescribed ε E Z)
    (hε : 0 < ε) (hM : 0 < M) (hb : ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M ∧ observe (Y t) ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Ici (0:ℝ), |field (Z t)| ≤ L ∧ observe (Z t) ≤ L := by
  have hn : 0 ≤ 4 * positiveMass (Z 0) (Y 0) :=
    mul_nonneg (by norm_num) (positiveMass_nonneg _ _)
  refine ⟨M + 4 * positiveMass (Z 0) (Y 0),add_pos_of_pos_of_nonneg hM hn,fun t ht => ⟨?_,?_⟩⟩
  · rw [hz.2.1 _ ht,← hy.2.1 _ ht]
    exact (hb t ht).1.trans (le_add_of_nonneg_right hn)
  linarith only [(hb t ht).2,observe_gap_le (Z t) (Y t),hz.positiveMass_le hy hε ht]

end PeriodicFronts

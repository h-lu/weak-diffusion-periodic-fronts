module
public import Solutions.TravelBump
public import ProofInterfaces.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strict physical interval and the strict mass floor
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η t x M : ℝ} {f : ℝ → ℝ}

theorem evolveN_contact (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) (x : ℝ) :
    ContactDerivatives (evolveN hε hη q) t x
      (pdeRate ε (amplitude hε hη q) (evolveN hε hη q) t x)
      (deriv (evolveN hε hη q t)) (deriv (deriv (evolveN hε hη q t)) x) :=
  ⟨evolveN_time hε hη q ht x, Eventually.of_forall ((evolveN_regular hε hη q).dx t ht),
    (evolveN_regular hε hη q).dxx t ht x⟩

theorem evolveN_above (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t)
    (hm : |amplitude hε hη q t| ≤ M) (x : ℝ) :
    AboveHeat ε M (evolveN hε hη q) t x ∧
    AboveHeat ε M (fun s z => 1 - evolveN hε hη q s z) t x := by
  let B := amplitude hε hη q t * (1-2*evolveN hε hη q t x)
  have hB : |B| ≤ M := by
    unfold B
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hm
    have hr := evolveN_range hε hη q ht x
    rw [abs_le]
    constructor <;> linarith [hr.1,hr.2]
  have he := evolveN_contact hε hη q ht x
  have h₁ : ContactDerivatives (fun _ _ => 1) t x 0 (fun _ => 0) 0 :=
    ⟨hasDerivAt_const _ _,Eventually.of_forall fun _ => hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  refine ⟨⟨_,_,_,B,he,hB,?_⟩,⟨_,_,_,B,h₁.sub he,hB,?_⟩⟩ <;>
    simp only [B,pdeRate,spatialD] <;> exact le_of_eq (by ring)

theorem evolveN_strict (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) (x : ℝ) :
    0 < evolveN hε hη q t x ∧ evolveN hε hη q t x < 1 := by
  have hs := half_pos ht
  have hs' := half_lt_self ht
  obtain ⟨M,_,hm⟩ := coefficient_bdd
    ((amplitude_cont hε hη q).mono Ioi_subset_Ici_self) hs t
  have hu := (evolveN_cont hε hη q).mono (show Icc (t/2) t ×ˢ (univ : Set ℝ) ⊆
    Ioi 0 ×ˢ univ from fun _ h => ⟨hs.trans_le h.1.1,mem_univ _⟩)
  have hd := fun r (hr : r ∈ Ioc (t/2) t) =>
    evolveN_above hε hη q (hs.trans hr.1) (hm r (Ioc_subset_Icc_self hr))
  obtain ⟨ha,hb⟩ := evolveN_ends hε hη q hs
  obtain ⟨y,hy⟩ := (hb.eventually_const_lt zero_lt_one).exists
  obtain ⟨z,hz⟩ := (ha.eventually_lt_const zero_lt_one).exists
  constructor
  · exact positive_propagation hε hs' hu
      (fun r hr w => (evolveN_range hε hη q (hs.trans_le hr.1) w).1) hy one_pos
      (fun r hr w _ => (hd r hr w).1)
  exact sub_pos.mp (positive_propagation (u := fun r w => 1 - evolveN hε hη q r w)
    hε hs' (continuousOn_const.sub hu)
    (fun r hr w => sub_nonneg.mpr (evolveN_range hε hη q (hs.trans_le hr.1) w).2)
    (sub_pos.mpr hz) one_pos (fun r hr w _ => (hd r hr w).2))

theorem missing_integrable (q : D d) : IntegrableOn (fun z => 1-density q z) (Ioi 0) := by
  refine (excess_integrable q).neg.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro z hz
  simp [step, show 0 < z from hz]

theorem strict_integral {s : Set ℝ} (hs : 0 < volume s)
    (hf : ∀ z, 0 < f z) (hi : IntegrableOn f s) :
    0 < ∫ z in s, f z := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (hf z).le) hi,
    show Function.support f = univ from eq_univ_of_forall fun z => (hf z).ne',
    Measure.restrict_apply_univ]
  exact hs

theorem observation_strict {q : D d} (ha : f =ᵐ[volume] density q)
    (hf : ∀ z, 0 < f z ∧ f z < 1) : floorS d < observe q := by
  have h₁ : 0 < observe q := by
    rw [observe,← integral_congr_ae (ae_restrict_of_ae ha)]
    exact mul_pos (by norm_num) (strict_integral (by simp [volume_Iio]) (fun z => (hf z).1)
      ((observe_integrable q).congr (ae_restrict_of_ae ha.symm)))
  have he : (fun z => 1-f z) =ᵐ[volume] fun z => 1-density q z :=
    (EventuallyEq.refl _ (fun _ => (1 : ℝ))).sub ha
  have h₂ : 0 < ∫ z in Ioi (0 : ℝ), 1 - density q z := by
    rw [← integral_congr_ae (ae_restrict_of_ae he)]
    exact strict_integral (by simp [volume_Ioi]) (fun z => sub_pos.mpr (hf z).2)
      ((missing_integrable q).congr (ae_restrict_of_ae he.symm))
  rw [floorS,mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),mul_zero]
  exact max_lt (by linarith [observation_split q]) h₁

theorem interior_flux (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    InteriorFlux ε (evolveX hε hη q) := by
  refine ⟨_,evolveX_classical_density hε hη q,fun t ht => ⟨evolveN_strict hε hη q ht,?_,?_⟩⟩
  · rw [sensor,evolveX_base hε hη q ht]
    exact observation_strict (evolveN_ae hε hη q ht) (evolveN_strict hε hη q ht)
  rw [electric,evolveX_base hε hη q ht]
  refine (observation_deriv hε hη q ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact congrArg observe (evolveX_base hε hη q hs)

end PeriodicFronts

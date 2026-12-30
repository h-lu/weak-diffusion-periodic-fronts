module
public import Solutions.ScalarSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order and strict positivity for scalar differences

The trace comparison uses only the order of the free heat contributions.
The remaining flux convolution is uniformly O(√t) up to the initial time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d e ε M C t T a b x y : ℝ} {A E : ℝ → ℝ}
  {Y : ℝ → D d} {Z : ℝ → D e} {u v : ST}

structure ScalarEquation (ε : ℝ) (A : ℝ → ℝ) (u : ST) : Prop where
  strips : OnStrips u
  range : ∀ t, 0 < t → ∀ x, u t x ∈ Icc (0:ℝ) 1
  contact : ∀ t, 0 < t → ∀ x, ∃ (g : ℝ → ℝ) (q : ℝ),
    ContactDerivatives u t x (ε*q + A t*(1-2*u t x)*g x) g q ∧
      g x = spatialD u t x
  slope : ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Ioc 0 T, ∀ x, |spatialD u t x| ≤ C/√t

theorem Plan.Prescribed.equation (h : Prescribed ε E Y) (hε : 0 < ε) :
    ScalarEquation ε (fun t => F (E t)) (scalarN ε Y) := by
  have hu := h.hasProfile hε
  refine ⟨hu.profile,hu.range,?_,fun _ hT => h.slope hε hT⟩
  intro t ht x
  refine ⟨spatialD (scalarN ε Y) t, spatialD (spatialD (scalarN ε Y)) t x,
    ⟨(hu.time _ ht x).congr_deriv ?_,Eventually.of_forall (hu.dx _ ht),hu.dxx _ ht x⟩,rfl⟩
  rw [pdeRate,coeff,h.2.1 _ ht.le]
  ring

theorem ScalarEquation.linear (hu : ScalarEquation ε A u) (hv : ScalarEquation ε A v)
    (hc : ContinuousOn A (Ici 0)) (hT : 0 < T) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, ∀ x, LinearAt ε M C (fun t x => u t x - v t x) t x := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono
    (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))
  have hM := (norm_nonneg _).trans (hm 0 (left_mem_Icc.mpr hT.le))
  obtain ⟨C,hC,hb⟩ := hv.slope _ hT
  refine ⟨M,2*M*C,hM,by positivity,?_⟩
  intro t ht x
  have ha := hm t (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs] at ha
  obtain ⟨f,p,h₁,_⟩ := hu.contact _ ht.1 x
  obtain ⟨g,q,h₂,hg⟩ := hv.contact _ ht.1 x
  refine ⟨_,_,_,A t*(1-2*u t x),-2*A t*g x,h₁.sub h₂,?_,?_,?_⟩
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ha
    obtain ⟨ha,hb⟩ := hu.range _ ht.1 x
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [hg,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) (hb t ht x)
      (abs_nonneg _) (by positivity)
  ring

theorem ScalarEquation.le (hu : ScalarEquation ε A u) (hv : ScalarEquation ε A v)
    (hε : 0 < ε) (hc : ContinuousOn A (Ici 0))
    (h₀ : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, u t x - v t x ≤ δ)
    (ht : 0 < t) (x : ℝ) : u t x ≤ v t x := by
  obtain ⟨_,_,hM,hC,hd⟩ := hu.linear hv hc ht
  exact sub_nonpos.mp (linear_upper hε hM hC (hu.strips.sub hv.strips) ht hd h₀ x)

theorem ScalarEquation.lt (hu : ScalarEquation ε A u) (hv : ScalarEquation ε A v)
    (hε : 0 < ε) (hc : ContinuousOn A (Ici 0)) (ha : 0 < a) (hb : a < b)
    (hh : ∀ t ∈ Icc a b, ∀ z, u t z ≤ v t z) (hy : u a y < v a y) (x : ℝ) :
    u b x < v b x := by
  obtain ⟨_,_,_,_,hd⟩ := hv.linear hu hc (ha.trans hb)
  exact sub_pos.mp (linear_strict hε ha hb (hv.strips.sub hu.strips)
    (fun _ ht => hd _ ⟨ha.trans ht.1,ht.2⟩) (fun _ ht z => sub_nonneg.mpr (hh _ ht z))
    (sub_pos.mpr hy) x)

theorem Plan.Prescribed.field_cont (h : Prescribed ε E Y) : ContinuousOn E (Ici 0) :=
  ((continuous_field d).comp_continuousOn h.1).congr fun _ ht => (h.2.1 _ ht).symm

theorem Plan.Prescribed.drift_zero (h : Prescribed ε E Y) (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |drift ε (ambientPath Y) t x| ≤ δ := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.field_cont.mono (show Icc 0 1 ⊆ Ici 0 from Icc_subset_Ici_self))
  have hc : Continuous (fun t => (heatCost ε * (2 * √t)) * (7*L/4)) := by fun_prop
  have ht := (hc.tendsto 0).eventually_lt_const (show
    (heatCost ε * (2 * √(0:ℝ))) * (7*L/4) < δ by simpa using hδ)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one),
    ht.filter_mono nhdsWithin_le_nhds] with t ht hh
  refine fun x => (drift_bound hε ht.1.le (h.segment hε ht.1.le).1
    (M := L) ?_ x).trans hh.le
  intro r hr
  change |field (Y r)| ≤ L
  rw [h.2.1 _ hr.1, ← Real.norm_eq_abs]
  exact hL _ (Icc_subset_Icc_right ht.2.le hr)

theorem Plan.Prescribed.order (hu : Prescribed ε E Y) (hv : Prescribed ε E Z)
    (hε : 0 < ε) (hi : density (Y 0) ≤ᵐ[volume] density (Z 0))
    (ht : 0 < t) (x : ℝ) : scalarN ε Y t x ≤ scalarN ε Z t x := by
  refine (hu.equation hε).le (hv.equation hε) hε (continuousOn_const.mul hu.field_cont)
    ?_ ht x
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,hu.drift_zero hε (half_pos hδ),
    hv.drift_zero hε (half_pos hδ)] with r hr hh hg
  intro z
  have hq : sweep (kernel ε r) (raw (Y 0).val) z ≤ sweep (kernel ε r) (raw (Z 0).val) z := by
    refine integral_mono_ae (heat_raw_int hε hr _ _) (heat_raw_int hε hr _ _) ?_
    filter_upwards [hi] with w hw
    exact mul_le_mul_of_nonneg_left hw (heat_pos hε hr _).le
  unfold scalarN profile
  linarith only [hq,(abs_le.mp (hh z)).2,(abs_le.mp (hg z)).1]

end PeriodicFronts

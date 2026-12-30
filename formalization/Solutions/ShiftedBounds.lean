module
public import Solutions.PositivePart
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated initial comparators and small one-sided mass errors
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε d k M t : ℝ} {Y : ℝ → D d} {E : ℝ → ℝ}

def compDatum (d e : ℝ) : D d := base (smooth_data d e).choose

theorem compDatum_density (d e : ℝ) :
    density (compDatum d e) =ᵐ[volume] (fun z => ref (z-d)) := (smooth_data d e).choose_spec.1

theorem compDatum_field (d e : ℝ) : field (compDatum d e) = e := (smooth_data d e).choose_spec.2

theorem exp_abs_integrable (hk : 0 < k) : Integrable (fun z : ℝ => exp (-k*|z|)) := by
  apply integrable_halves (d := 0)
  · apply (integrableOn_exp_mul_Iic hk 0).congr_fun _ measurableSet_Iic
    intro z hz
    dsimp only
    rw [abs_of_nonpos hz,neg_mul_neg]
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).congr_fun _ measurableSet_Ioi
  intro z hz
  dsimp only
  rw [abs_of_pos hz]

theorem Plan.Prescribed.exp_majorant (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] (fun z => ref (z-d)))
    (hM : 0 < M) (hb : ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M ∧ observe (Y t) ≤ M) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t, 0 < t → ∀ᵐ z, |density (Y t) z-step z| ≤ g z := by
  obtain ⟨k,B,hk,hB,hg⟩ := h.exp_tail hε hi hM hb
  refine ⟨fun z => (B*exp (k*|d|))*exp (-k*|z|),
    (exp_abs_integrable hk).const_mul _,fun t ht => ?_⟩
  filter_upwards [h.version hε ht] with z hz
  have hr := h.bounds hε ht z
  rw [← hz,mul_assoc,← exp_add,step]
  split_ifs with h'
  · rw [abs_of_nonpos (sub_nonpos.mpr hr.2),neg_sub,abs_of_pos h']
    have he := (hg t ht (z-d)).2
    rw [add_sub_cancel] at he
    exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left (le_abs_self d) hk.le])) hB.le)
  rw [sub_zero,abs_of_nonneg hr.1,abs_of_nonpos (le_of_not_gt h')]
  have he := (hg t ht (d-z)).1
  rw [sub_sub_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left (neg_le_abs d) hk.le])) hB.le)

theorem ref_increasing : StrictMono ref :=
  strictMono_of_deriv_pos (fun x => (hasDeriv_ref x).deriv.symm ▸ positive_refD x)

theorem ref_ends : Tendsto ref atBot (𝓝 0) ∧ Tendsto ref atTop (𝓝 1) := by
  have he : sigmoid 2 0 = ref := by ext; norm_num [sigmoid]
  rw [← he]
  exact ⟨sigmoid_left (by norm_num) _,sigmoid_right (by norm_num) _⟩

def shiftError (p : D d) (s z : ℝ) : ℝ :=
  max (density p z - ref (z+s)) 0 + max (ref (z-s) - density p z) 0

theorem shiftError_bound (p : D d) {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    |shiftError p s z| ≤ 2 * |density p z - ref z| := by
  have hl := ref_increasing.monotone (sub_le_self z hs)
  have hr := ref_increasing.monotone (le_add_of_nonneg_right (a := z) hs)
  unfold shiftError
  rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)),two_mul]
  exact add_le_add (max_le (by linarith [le_abs_self (density p z-ref z)]) (abs_nonneg _))
    (max_le (by linarith [neg_le_abs (density p z-ref z)]) (abs_nonneg _))

theorem shiftError_tendsto (p : D d) : Tendsto (fun s => ∫ z, shiftError p s z) atTop (𝓝 0) := by
  have hi := (l1_integrable _).congr (ref_sub_ae p)
  have hh : Integrable (fun z => 2 * |density p z - ref z|) := hi.abs.const_mul 2
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hh ?_
  · refine Eventually.of_forall fun s => ?_
    exact (((density_measurable p).sub (ref_cont.comp
      (continuous_id'.add continuous_const)).measurable).max measurable_const |>.add
       (((ref_cont.comp (continuous_id'.sub continuous_const)).measurable.sub
        (density_measurable p)).max measurable_const)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with s hs
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact shiftError_bound p hs z
  filter_upwards [data_range p] with z hz
  have hl := ref_ends.1.comp (tendsto_atBot_add_const_left atTop z tendsto_neg_atTop_atBot)
  have hr := ref_ends.2.comp (tendsto_atTop_add_const_left atTop z tendsto_id)
  have h₁ := (hr.const_sub (density p z)).max (tendsto_const_nhds (x := (0:ℝ)))
  have h₂ := (hl.sub_const (density p z)).max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_right (sub_nonpos.mpr hz.2)] at h₁
  rw [max_eq_right (sub_nonpos.mpr hz.1)] at h₂
  simpa only [zero_add] using! h₁.add h₂

theorem compDatum_error (p : D d) (s e : ℝ) :
    positiveMass p (compDatum (-s) e) + positiveMass (compDatum s e) p =
      ∫ z, shiftError p s z := by
  rw [positiveMass,positiveMass,← integral_add (surplus_integrable _ _) (surplus_integrable _ _)]
  refine integral_congr_ae ?_
  filter_upwards [compDatum_density (-s) e,compDatum_density s e] with z hz hz'
  simp only [surplus,shiftError,hz,hz',sub_neg_eq_add]

end PeriodicFronts

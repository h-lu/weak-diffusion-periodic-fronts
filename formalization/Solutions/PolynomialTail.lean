module
public import Solutions.EnvelopeTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary real moment orders in the spatial tail estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology ENNReal
set_option autoImplicit false
variable {ν rate p C t d : ℝ}

theorem power_exp_bound (hr : 0 < rate) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → (1+t)^p * exp (-rate*t) ≤ C := by
  let f := fun t : ℝ => (1+t)^p * exp (-rate*t)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p rate hr).comp
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have ht : Tendsto f atTop (𝓝 0) := by
    rw [← zero_mul (exp rate)]
    refine (he.mul_const (exp rate)).congr' (Eventually.of_forall fun s => ?_)
    change (1+s)^p * exp (-rate*(1+s)) * exp rate = _
    rw [mul_assoc, ← exp_add,show -rate*(1+s)+rate = -rate*s by ring]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually_lt_const zero_lt_one)
  have hc : Continuous f := by
    exact ((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr hp)).mul
      (continuous_exp.comp (continuous_const.mul continuous_id'))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 T))
  refine ⟨max 1 M,lt_max_of_lt_left one_pos,fun t h => ?_⟩
  rcases le_total T t with h'|h'
  · exact (hT t h').le.trans (le_max_left _ _)
  exact (le_abs_self (f t)).trans ((by rw [← Real.norm_eq_abs]; exact hM t ⟨h,h'⟩ :
    |f t| ≤ M).trans (le_max_right _ _))

def CapEstimate (ν rate p C : ℝ) : Prop :=
  ∀ t r : ℝ, 0 ≤ t → 0 ≤ r →
    (1+t)^p * min 1 (exp (ν*r-rate*t)) ≤ C * (1+r)^p

theorem polynomial_cap (hν : 0 < ν) (hr : 0 < rate) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ CapEstimate ν rate p C := by
  obtain ⟨M,hM,hm⟩ := power_exp_bound (half_pos hr) hp
  let A := 1+2*ν/rate
  have ha : 0 < A := by unfold A; positivity
  let C := max M (A^p)
  refine ⟨C,lt_max_of_lt_left hM,fun t r ht h => ?_⟩
  rcases le_total (ν*r) (rate*t/2) with h₀|h₀
  · have he : ν*r-rate*t ≤ -(rate/2)*t := by linarith
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (exp_le_exp.mpr he))
      (by positivity : 0 ≤ (1+t)^p)).trans ((hm t ht).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right (le_max_of_le_left hM.le)
          (one_le_rpow (le_add_of_nonneg_right h) hp))))
  have h₁ : 1+t ≤ A*(1+r) := by
    have h₂ : t ≤ 2*ν/rate*r := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith
    have h₃ : 0 ≤ 2*ν/rate := by positivity
    unfold A
    linarith
  have h₂ := rpow_le_rpow (by positivity) h₁ hp
  rw [mul_rpow ha.le (by positivity)] at h₂
  exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
    (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem CapEstimate.rearrange (he : CapEstimate ν rate p C) (ht : 0 ≤ t)
    {r : ℝ} (hr : 0 ≤ r) :
    min 1 (exp (ν*r-rate*t)) ≤ C * (1+t)^(-p) * (1+r)^p := by
  rw [rpow_neg (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀' (by positivity)]
  exact he _ _ ht hr

theorem CapEstimate.exponential (he : CapEstimate ν rate p C) (hr : 0 < rate)
    (ht : 0 ≤ t) : exp (-rate*t) ≤ C * (1+t)^(-p) := by
  have h := he.rearrange ht (le_refl 0)
  rw [mul_zero,zero_sub,← neg_mul,
    min_eq_right (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hr.le) ht)),add_zero,one_rpow,mul_one] at h
  exact h

theorem CapEstimate.tail_bound (he : CapEstimate ν rate p C) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (x y : X d) (z : ℝ) :
    t^p * tail ν rate t x y z ≤ C * (moment d p z * |deltaN x y z|) := by
  unfold tail moment
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (rpow_le_rpow ht (le_add_of_nonneg_left zero_le_one) hp)
      (le_min zero_le_one (exp_pos _).le)).trans (he _ _ ht (abs_nonneg _))) (abs_nonneg _)

theorem CapEstimate.envelope_bound (he : CapEstimate ν rate p C) (hr : 0 < rate)
    (x y : X d) (hw : weighted (moment d p) x y < ⊤) (ht : 0 ≤ t) :
    envelope ν rate t x y ≤ C * (1+t)^(-p) * (weighted (moment d p) x y).toReal := by
  rw [envelope,weighted_value (moment_meas d p) (fun z => (moment_pos _ _ z).le) _ _ hw,
    mul_add,← integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (he.exponential hr ht)
    (hDist_nonneg _ _)) (integral_mono (tail_integrable _ _ _ _ _)
      ((moment_int hw).const_mul _) fun z => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he.rearrange ht (abs_nonneg _)) (abs_nonneg _)

end PeriodicFronts

module
public import Solutions.LevelTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An integrable series for the invariant probability on the actual level interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace LevelTransition

variable {P : ℝ → ℝ → ℝ} {C r : ℝ} {v : ℝ → ℝ}

/-- The term of order zero is the common density. Subsequent terms are
computed with the residual kernel P of mass 1−r. -/
def term (P : ℝ → ℝ → ℝ) (r : ℝ) : ℕ → ℝ → ℝ
  | 0 => common r
  | i+1 => transport P (term P r i)

def series (P : ℝ → ℝ → ℝ) (r x : ℝ) := ∑' i : ℕ, term P r i x

def amount (r : ℝ) (i : ℕ) := r*(1-r)^i

theorem amount_total (hr : r ∈ Ioc (0:ℝ) 1) : HasSum (amount r) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hr.2)
    (sub_lt_self (1:ℝ) hr.1)).mul_left r
  rw [sub_sub_cancel,mul_inv_cancel₀ hr.1.ne'] at h
  exact h

theorem Rows.term_density (h : Rows P (1-r) C) (hr : r ∈ Ioc (0:ℝ) 1) (i : ℕ) :
    Density (term P r i) (amount r i) := by
  induction i with
  | zero =>
    rw [term,amount,pow_zero,mul_one]
    exact common_density hr.1.le
  | succ i ih =>
    rw [term,show amount r (i+1) = amount r i * (1-r) by
      rw [amount,amount,pow_succ,mul_assoc]]
    exact h.push ih

theorem Rows.summable (h : Rows P (1-r) C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ levels) : Summable (fun i => term P r i x) := by
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le
    (fun i => (h.term_density hr (i+1)).2.1 x hx)
    (fun i => h.majorant (h.term_density hr i) hx)
    ((amount_total hr).summable.mul_right (C*(1-x)))

theorem Rows.series_mass (h : Rows P (1-r) C) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ x in levels, series P r x) = 1 := by
  have hnorm (i : ℕ) : (∫ x in levels, ‖term P r i x‖) = amount r i := by
    have ht := h.term_density hr i
    refine Eq.trans ?_ ht.2.2
    exact setIntegral_congr_fun measurableSet_Ico fun x hx =>
      Real.norm_of_nonneg (ht.2.1 x hx)
  have hs : Summable (fun i => ∫ x in levels, ‖term P r i x‖) := by
    simp_rw [hnorm]
    exact (amount_total hr).summable
  unfold series
  rw [← integral_tsum_of_summable_integral_norm (F := term P r)
    (fun i => (h.term_density hr i).1) hs]
  exact (tsum_congr (fun i => (h.term_density hr i).2.2)).trans (amount_total hr).tsum_eq

theorem Rows.series_density (h : Rows P (1-r) C) (hr : r ∈ Ioc (0:ℝ) 1) :
    Density (series P r) 1 := by
  have hm := h.series_mass hr
  refine ⟨?_,fun x hx => tsum_nonneg fun i => (h.term_density hr i).2.1 x hx,hm⟩
  by_contra hf
  exact one_ne_zero (hm.symm.trans (integral_undef hf))

/-- The series passes through the residual kernel for each x, without
discarding a null set of observation levels. -/
theorem Rows.series_recurrence (h : Rows P (1-r) C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ levels) : series P r x = common r x + transport P (series P r) x := by
  let F : ℕ → ℝ → ℝ := fun i y => term P r i y * P y x
  have hi (i : ℕ) : IntegrableOn (F i) levels := h.at_level (h.term_density hr i).1 hx
  have hnorm (i : ℕ) : (∫ y in levels, ‖F i y‖) = term P r (i+1) x := by
    rw [term,transport]
    exact setIntegral_congr_fun measurableSet_Ico (fun y hy =>
      Real.norm_of_nonneg (mul_nonneg ((h.term_density hr i).2.1 y hy) (h.nonneg y hy x hx)))
  have hs : Summable (fun i => ∫ y in levels, ‖F i y‖) := by
    simp_rw [hnorm]
    exact (summable_nat_add_iff 1).mpr (h.summable hr hx)
  have eq : (∑' i, term P r (i+1) x) = transport P (series P r) x := by
    change (∑' i, ∫ y in levels, F i y) = _
    rw [integral_tsum_of_summable_integral_norm (F := F) hi hs]
    exact setIntegral_congr_fun measurableSet_Ico (fun _ _ => tsum_mul_right)
  exact (h.summable hr hx).tsum_eq_zero_add.trans (congrArg (common r x + ·) eq)

end LevelTransition
end PeriodicFronts

module
public import Solutions.EndExpense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform vanishing of the squared exterior coefficient
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem majorant_integral (hc : 0 < ρ) (hk : 0 ≤ k) (hz : z ≤ 1) :
    (∫ x in Ico z 1, majorant ρ k x) ≤ 4*k*ρ := by
  have hd (x : ℝ) (hx : x ∈ uIcc z 1) :
      HasDerivAt (fun y => 4*k*ρ*profile ρ k y) (majorant ρ k x) x :=
    (profile_deriv hc hk (show x ∈ Icc z 1 by rwa [uIcc_of_le hz] at hx).2).const_mul _
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((majorant_cont hc hk).intervalIntegrable_of_Icc hz)]
  have he : profile ρ k 1 = 1 := by
    rw [profile,denominator,sub_self,mul_zero,add_zero,div_self (sq_pos_of_pos hc).ne']
  rw [he,mul_one]
  exact sub_le_self _ (mul_nonneg (by positivity)
    (div_nonneg (sq_nonneg _) (denominator_pos hc hk hz).le))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem tail_cost (hg : gap d ≤ 1/2) (h : ∀ x ∈ levels, 1/5 ≤ press f w x) :
    CutCost.tailNorm d f w ^ 2 ≤ 4*spread*capLength d := by
  have hc := (cap_spec hn).1.1
  have hz := (hf.level low_band).2.le
  have hm : IntegrableOn (majorant (capLength d) spread) (Ico (f.z sLow) 1) :=
    ((majorant_cont hc spread_pos.le).integrableOn_compact isCompact_Icc).mono_set
      Ico_subset_Icc_self
  rw [CutCost.norm_square hn hf hw]
  exact (setIntegral_mono_on (CutCost.expense_int hn hf hw) hm measurableSet_Ico
    (fun _ hx => expense_le hn hf hw hg h hx)).trans (majorant_integral hc spread_pos.le hz)

omit hf in
theorem realized_tail (hg : gap d ≤ 1/2) (ho : Occurs d G) (t : ℝ) :
    CutCost.tailNorm d (G t) w ^ 2 ≤ 4*spread*capLength d :=
  tail_cost hn (ho.1 t) hw hg (fun _ hx => EndGap.floor hn hw ho t hx)

end EndGap

end PeriodicFronts

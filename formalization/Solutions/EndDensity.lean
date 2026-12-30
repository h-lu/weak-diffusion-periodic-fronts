module
public import Solutions.EndRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic integration of the common spatial majorant
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem denom_lower (T : ℝ) (hy : y ≤ 1) : 1 ≤ 1+T^6*(1-y) :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hy))

theorem density_cont (T : ℝ) : ContinuousOn (density T) (Icc (0:ℝ) 1) :=
  continuousOn_const.div (continuousOn_const.add
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    (fun _ hx => (zero_lt_one.trans_le (denom_lower T hx.2)).ne')

theorem density_int (T : ℝ) (hz : z ≤ 1) : IntegrableOn (density T) (Ico 0 z) :=
  ((density_cont T).integrableOn_compact isCompact_Icc).mono_set
    (fun _ hx => ⟨hx.1,hx.2.le.trans hz⟩)

theorem density_deriv (ht : 0 < T) (hx : x ≤ 1) :
    HasDerivAt (fun y : ℝ => (-32/T^6)*log (1+T^6*(1-y))) (density T x) x := by
  have ha := zero_lt_one.trans_le (denom_lower T hx)
  have hh := ((((hasDerivAt_id' x).const_sub 1).const_mul (T^6)).const_add 1).log ha.ne'
  refine (hh.const_mul _).congr_deriv ?_
  unfold density
  field_simp

theorem density_total (hT : 100 ≤ T) :
    (∫ x in levels, density T x) ≤ 224/T^5 := by
  have ht : 1 ≤ T := by linarith only [hT]
  have ht0 := zero_lt_one.trans_le ht
  have hu : 1+T^6 ≤ T^7 := by
    linarith only [one_le_pow₀ ht (n := 6),mul_le_mul_of_nonneg_left hT (pow_nonneg ht0.le 6)]
  have hh := Real.log_le_log (by positivity) hu
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  have ha : log (1+T^6) ≤ 7*T := by
    linarith only [hh,Real.log_le_sub_one_of_pos ht0]
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :=
    density_deriv ht0 (show x ∈ Icc (0:ℝ) 1 by rwa [uIcc_of_le zero_le_one] at hx).2
  rw [levels,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((density_cont T).intervalIntegrable_of_Icc zero_le_one),
    sub_self,mul_zero,add_zero,Real.log_one,mul_zero,sub_zero,mul_one]
  field_simp
  linarith only [ha]

theorem density_short (hT : 100 ≤ T) (hz : z ∈ levels) :
    (∫ x in Ico 0 z, density T x) ≤ 224/T^5 := by
  apply le_trans _ (density_total hT)
  refine setIntegral_mono_set (density_int T le_rfl) ?_ (TrialFlow.short hz).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact (density_positive T hx.2.le).le

end EndGap

end PeriodicFronts

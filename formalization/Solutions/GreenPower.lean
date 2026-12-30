module
public import Solutions.GreenSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exact endpoint integrals for the growth class in the past problem
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

def power (p x : ℝ) := (1-x)^p

def size (x : ℝ) := power (-1/4) x

theorem power_pos (p : ℝ) (hx : x ∈ levels) : 0 < power p x :=
  rpow_pos_of_pos (sub_pos.mpr hx.2) p

theorem size_pos (hx : x ∈ levels) : 0 < size x := power_pos _ hx

theorem power_step (p : ℝ) (hx : x ∈ levels) :
    (1-x) * power p x = power (1+p) x := by
  rw [power,power,rpow_add (sub_pos.mpr hx.2),rpow_one]

theorem size_sq (hx : x ∈ levels) : size x ^ 2 = power (-1/2) x := by
  unfold size power
  rw [sq,← rpow_add (sub_pos.mpr hx.2)]
  norm_num

theorem size_major (hx : x ∈ levels) (C : ℝ) : (1-x)*major C x = C*size x := by
  change (1-x)*(C*power (-5/4) x) = _
  rw [mul_left_comm,power_step _ hx,show (1:ℝ)+ -5/4 = -1/4 by norm_num]
  rfl

theorem power_limit {p : ℝ} (hp : 0 < p) :
    Tendsto (power p) (𝓝[<] 1) (𝓝 0) := by
  have he : Continuous (power p) :=
    (continuous_const.sub continuous_id').rpow_const fun _ => Or.inr hp.le
  have hh := (he.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  simpa only [power,sub_self,zero_rpow hp.ne'] using hh

theorem power_deriv (p : ℝ) (hx : x ∈ levels) :
    HasDerivAt (power p) (-p * power (p-1) x) x := by
  have hh := ((hasDerivAt_id' x).const_sub (1:ℝ)).rpow_const (p := p)
    (Or.inl (sub_pos.mpr hx.2).ne')
  refine hh.congr_deriv ?_
  unfold power
  ring

theorem power_tail {p : ℝ} (hp : -1 < p) (hy : y ∈ levels) :
    IntegrableOn (power p) (Ico y 1) ∧
    (∫ x in Ico y 1, power p x) = power (p+1) y / (p+1) := by
  have ha : 0 < p+1 := by linarith only [hp]
  let u := fun x => -(power (p+1) x / (p+1))
  have hd (x : ℝ) (hx : x ∈ Ico y 1) : HasDerivAt u (power p x) x := by
    have hh := power_deriv (p+1) (show x ∈ levels from ⟨hy.1.trans hx.1,hx.2⟩)
    rw [add_sub_cancel_right] at hh
    exact (hh.div_const (p+1)).neg.congr_deriv (by field_simp)
  have hu : Tendsto u (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_div,neg_zero] using ((power_limit ha).div_const (p+1)).neg
  have h := integrate_level_deriv hy hd
    (fun x hx => (power_pos p ⟨hy.1.trans hx.1,hx.2⟩).le) hu
  exact ⟨h.1,h.2.trans (neg_neg _)⟩

theorem size_tail (hy : y ∈ levels) :
    IntegrableOn size (Ico y 1) ∧ (∫ x in Ico y 1, size x) = (4/3)*((1-y)*size y) := by
  have h := power_tail (show (-1:ℝ) < -1/4 by norm_num) hy
  refine ⟨h.1,h.2.trans ?_⟩
  rw [size,power_step _ hy,add_comm (1:ℝ) (-(1:ℝ)/4)]
  ring

theorem size_sq_integrable : IntegrableOn (fun x => size x ^ 2) levels := by
  refine (power_tail (show (-1:ℝ) < -1/2 by norm_num) zero_level).1.congr_fun
    (fun _ hx => (size_sq hx).symm) measurableSet_Ico

theorem size_sq_limit : Tendsto (fun x => (1-x)*size x ^ 2) (𝓝[<] 1) (𝓝 0) := by
  refine (power_limit (show (0:ℝ) < 1+ -1/2 by norm_num)).congr' ?_
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  rw [size_sq hx,power_step _ hx]

theorem major_integral (C : ℝ) (hy : y ∈ levels) :
    IntegrableOn (major C) (Ico 0 y) ∧
      (∫ x in Ico 0 y, major C x) = 4*C*(size y-1) := by
  have hm : ∀ x ∈ Icc 0 y, x ∈ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hy.2⟩
  have hc : ContinuousOn (major C) (Icc 0 y) :=
    fun _ hx => (major_cont _ (hm _ hx)).continuousWithinAt
  let G := fun x => 4*C*size x
  have hd (x : ℝ) (hx : x ∈ Icc 0 y) : HasDerivAt G (major C x) x := by
    have hh := power_deriv (-1/4) (hm x hx)
    rw [show (-1:ℝ)/4-1 = -5/4 by norm_num] at hh
    refine (hh.const_mul (4*C)).congr_deriv ?_
    unfold major power
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := y) (f := G) (f' := major C) (fun x hx => hd _ (by
      rwa [uIcc_of_le hy.1] at hx)) (hc.intervalIntegrable_of_Icc hy.1)
  refine ⟨(hc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self,?_⟩
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.1,he]
  unfold G
  rw [show size 0 = 1 by simp [size,power]]
  ring

end Green
end PeriodicFronts

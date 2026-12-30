module
public import Solutions.GreenGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovery of a smooth function from the weighted second derivative, including the open end
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

def terminal (f : ℝ → ℝ) (x : ℝ) := (1-x)*flux f x + weighted f x

structure Domain (f : ℝ → ℝ) : Prop where
  regular : Smooth f
  Neumann : flux f 0 = 0
  moment : IntegrableOn (fun x => (1-x)*dual f x) levels
  trace : Tendsto (terminal f) (𝓝[<] 1) (𝓝 0)

theorem Smooth.terminal (hf : Smooth f) (hx : x ∈ levels) :
    HasDerivAt (Green.terminal f) (-2*((1-x)*dual f x)) x := by
  refine ((((hasDerivAt_id' x).const_sub 1).fun_mul (hf.flux_deriv hx)).fun_add
    (hf.weighted hx)).congr_deriv ?_
  ring

namespace Domain
variable (hf : Domain f)
include hf

theorem before (hy : y ∈ levels) : IntegrableOn (dual f) (Ico 0 y) := by
  have hc : Icc 0 y ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hy.2⟩
  exact ((hf.regular.dual_cont.mono hc).integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self

theorem first_identity (hy : y ∈ levels) : (-2)*prior (dual f) y = flux f y := by
  have hi : IntervalIntegrable (fun x => -2*dual f x) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le hy.1).mpr
      ((hf.before hy).const_mul (-2:ℝ))
  have hd (x : ℝ) (hx : x ∈ uIcc 0 y) :
      HasDerivAt (flux f) (-2*dual f x) x := by
    rw [uIcc_of_le hy.1] at hx
    exact hf.regular.flux_deriv ⟨hx.1,hx.2.trans_lt hy.2⟩
  rw [prior,← integral_const_mul,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hy.1,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    hf.Neumann,sub_zero]

theorem last_identity (hy : y ∈ levels) : 2 * after (dual f) y = terminal f y := by
  let w := fun t => (-2:ℝ)*((1-t)*dual f t)
  have hi : IntervalIntegrable w volume y 1 :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le hy.2.le).mpr
      ((hf.moment.mono_set (Ico_subset_Ico_left hy.1)).const_mul _)
  have hd (t : ℝ) (ht : t ∈ Ioo y 1) : HasDerivAt (terminal f) (w t) t :=
    hf.regular.terminal (show t ∈ levels from ⟨hy.1.trans ht.1.le,ht.2⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy.2 hd hi
    ((hf.regular.terminal hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf.trace
  unfold w at he
  rw [intervalIntegral.integral_of_le hy.2.le,← integral_Ico_eq_integral_Ioc,integral_const_mul] at he
  unfold after
  linarith only [he]

theorem represents (hy : y ∈ levels) : (∫ x in levels, Plan.K y x * dual f x) = f y := by
  rw [weighted_rep hy (hf.before hy) (hf.moment.mono_set (Ico_subset_Ico_left hy.1)),
    div_eq_iff (B_pos (levels_open hy)).ne']
  have h₁ := hf.first_identity hy
  have h₂ := hf.last_identity hy
  unfold terminal weighted at h₂
  unfold value
  linarith only [h₂,congrArg ((1-y) * ·) h₁]

theorem kernel_integrable (hy : y ∈ levels) :
    IntegrableOn (fun x => Plan.K y x * dual f x) levels := by
  have h₁ := IntegrableOn.congr_fun ((hf.before hy).const_mul (2/(1+y)))
    (g := fun x => Plan.K y x * dual f x)
    (fun _ hx => by dsimp only; rw [left hy hx.2.le]) measurableSet_Ico
  have h₂ := IntegrableOn.congr_fun
    ((hf.moment.mono_set (Ico_subset_Ico_left hy.1)).const_mul (2/B y))
    (g := fun x => Plan.K y x * dual f x)
    (fun _ hx => by dsimp only; rw [right hx.1,mul_assoc]) measurableSet_Ico
  rw [levels,← Ico_union_Ico_eq_Ico hy.1 hy.2.le]
  exact h₁.union h₂

end Domain

end Green
end PeriodicFronts

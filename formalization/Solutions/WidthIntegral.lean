module
public import Solutions.WidthQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An upper bound by the maximum of a quadratic on a compact interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem total_quadratic (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m) (hr : 0 < r) :
    ∃ x ∈ Icc 0 m, total a b m r ≤ 2*a*x-(b+1/r)*x^2 := by
  have hp : 0 < 1+b*r := by positivity
  by_cases h : a*r ≤ m*(1+b*r)
  · refine ⟨a*r/(1+b*r),⟨by positivity,(div_le_iff₀ hp).mpr h⟩,
      (near_zero ha hb hr.le m).trans_eq ?_⟩
    field_simp
    ring
  have hv : m < (a-b*m)*r := by linarith only [h]
  have hn := pos_of_mul_pos_left (hm.trans hv) hr.le
  let t := m/(a-b*m)
  have ht : 0 < t := div_pos hm hn
  have htr : t ≤ r := (div_le_iff₀ hn).mpr (by linarith only [hv])
  have hd : 0 < 1+b*t := by positivity
  have he : a*t = m*(1+b*t) := by
    have hh : t*(a-b*m) = m := div_mul_cancel₀ _ hn.ne'
    linarith only [hh]
  have hu : a^2*t/(1+b*t) = a*m := by
    rw [div_eq_iff hd.ne']
    linarith only [congrArg (a * ·) he]
  have hw : m^2*((r-t)/(t*r)) = (a-b*m)*m - m^2/r := by
    field_simp
    linarith only [congrArg (r * ·) he]
  refine ⟨m,right_mem_Icc.mpr hm.le,(split_cost ha hb hm ht htr).trans_eq ?_⟩
  rw [hu,hw]
  ring

theorem total_tangent (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m) (hr : 0 < r) (v : ℝ) :
    total a b m r ≤ (b+1/r)*v^2 + 2*m*max (a-(b+1/r)*v) 0 := by
  obtain ⟨x,hx,he⟩ := total_quadratic ha hb hm hr
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (a-(b+1/r)*v) 0) hx.1
  have h₂ := mul_le_mul_of_nonneg_right hx.2 (le_max_right (a-(b+1/r)*v) 0)
  linarith only [h₁.trans h₂,he,mul_nonneg (show 0 ≤ b+1/r by positivity) (sq_nonneg (x-v))]

theorem total_cap (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m) (hr : 0 < r)
    (hs : b*m ≤ a) : total a b m r ≤ 2*a*m-b*m^2 := by
  obtain ⟨x,hx,he⟩ := total_quadratic ha hb hm hr
  linarith only [he,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hs),
    mul_nonneg hb (sq_nonneg (x-m)),mul_nonneg (one_div_pos.mpr hr).le (sq_nonneg x)]

end WidthBound

end PeriodicFronts

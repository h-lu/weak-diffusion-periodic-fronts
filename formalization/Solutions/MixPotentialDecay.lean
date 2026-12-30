module
public import Solutions.MixPairCapture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Forced decay of the centered potential on the full closed time strip
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Envelope
variable (R : Envelope α k K)

theorem test_pos : 0 < 8/R.δ := div_pos (by norm_num) R.small

theorem ratio_decay (F : Flow α k K l r) (he : 0 < ε) :
    ∀ t ∈ Icc l r, ∀ z ∈ levels ×ˢ levels,
    clock R.γ l t*R.ratio ε (F.g t) z ≤ (8/R.δ)*F.budget R.γ t := by
  refine F.compare_zero R.decay.le R.test_pos.le (R.ratio_cont he.le F.cont)
    (R.ratio_capture F he)
    (fun _ hz => R.ratio_bound he.le (F.slice (left_mem_Icc.mpr F.interval.le)) hz) ?_
  intro t ht z hz _ hp hm
  obtain ⟨v,hv,hh⟩ := R.ratio_deriv F ht he.le hz hp hm
  refine ⟨v,fun u => R.ratio ε (F.j u) z,hv,?_,
    fun u hu => R.ratio_bound he.le (F.source hu) hz,hh⟩
  have hc := R.ratio_cont he.le (F.smooth F.j (by simp)).continuousOn
  exact (hc.comp (f := fun u : ℝ => (u,z)) (continuousOn_id.prodMk continuousOn_const)
    (show MapsTo (fun u => (u,z)) F.regular (F.regular ×ˢ (levels ×ˢ levels)) from
      fun _ hu => ⟨hu,hz⟩)).continuousAt (F.open_regular.mem_nhds ht)

theorem difference_decay (F : Flow α k K l r) (he : 0 < ε)
    (ht : t ∈ Icc l r) (hx : x ∈ levels) (hy : y ∈ levels) :
    clock R.γ l t*(shapePotential (F.g t) x-shapePotential (F.g t) y) ≤
      (8/R.δ)*F.budget R.γ t*(R.P ε x+R.P ε y) := by
  have hh := R.ratio_decay F he t ht (x,y) ⟨hx,hy⟩
  rw [ratio,← mul_div_assoc] at hh
  exact (div_le_iff₀ (R.sum_pos he.le hx hy)).mp hh

theorem potential_decay (F : Flow α k K l r) (he : 0 < ε)
    (ht : t ∈ Icc l r) (hx : x ∈ levels) :
    clock R.γ l t*|shapePotential (F.g t) x| ≤
      2*(8/R.δ)*F.budget R.γ t*R.P ε x := by
  have hh := R.difference_decay F he ht hx zero_level
  have hl := R.difference_decay F he ht zero_level hx
  rw [shapePotential_zero] at hh hl
  have hm := mul_le_mul_of_nonneg_left (R.P_min he.le (levels_open hx))
    (mul_nonneg R.test_pos.le (F.budget_nonneg R.γ ht))
  rw [← abs_of_pos (clock_pos R.γ l t),← abs_mul]
  exact abs_le.mpr ⟨by linarith only [hl,hm],by linarith only [hh,hm]⟩

theorem potential_final (F : Flow α k K l r)
    (ht : t ∈ Icc l r) (hx : x ∈ levels) :
    clock R.γ l t*|shapePotential (F.g t) x| ≤
      2*(8/R.δ)*F.budget R.γ t*(1+R.δ*B x^(-α)) := by
  apply ge_of_tendsto (tendsto_const_nhds.mul (R.P_limit x))
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact R.potential_decay F he ht hx

end Envelope

end Mix

end PeriodicFronts

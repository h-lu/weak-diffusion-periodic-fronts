module
public import Solutions.MixEnergyHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Forced exponential decay of the full quadratic energy
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Scales
variable (D : Scales k K)

theorem quotient_time (R : Envelope α k K) (F : Flow α k K l r)
    (ht : t ∈ F.regular) (hx : x ∈ levels) (hp : 0 < D.amp (F.g t) x) (ε : ℝ) :
    HasDerivAt (fun u => D.quotient R ε (F.g u) x)
      (D.velocity F t x / D.amp (F.g t) x / R.P ε x) t := by
  refine HasDerivAt.div_const (d := R.P ε x) ?_
  have hi : 0 < D.E (F.g t) x := Real.sqrt_pos.mp hp
  refine ((D.E_time F ht hx).sqrt hi.ne').congr_deriv ?_
  rw [amp,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem amp_decay (R : Envelope α k K) (F : Flow α k K l r) (he : 0 < ε) :
    ∀ t ∈ Icc l r, ∀ x ∈ levels,
    clock R.γ l t*D.quotient R ε (F.g t) x ≤ D.threshold R*F.budget R.γ t := by
  refine F.compare_zero R.decay.le (D.threshold_pos R).le (D.quotient_cont R F he.le)
    (D.quotient_capture R F he)
    (fun _ hx => D.quotient_le R he.le (F.slice (left_mem_Icc.mpr F.interval.le)) hx) ?_
  intro t ht x hx hh hp hm
  have hu := R.P_pos he.le (levels_open hx)
  have hv : 0 < D.amp (F.g t) x := (div_pos_iff_of_pos_right hu).mp hp
  refine ⟨_,fun u => D.linearSize (F.j u) x / R.P ε x,D.quotient_time R F ht hx hv ε,?_,
    fun _ hs => D.source_le R he.le (F.source hs) hx,?_⟩
  · have h := D.linearSize_cont (F.smooth F.j (by simp)).continuousOn
    have hi : ContinuousOn (fun u => D.linearSize (F.j u) x) F.regular :=
      h.comp (f := fun u : ℝ => (u,x)) (continuousOn_id.prodMk continuousOn_const)
        (show MapsTo (fun u => (u,x)) F.regular (F.regular ×ˢ openLevels) from
          fun _ hs => ⟨hs,levels_open hx⟩)
    exact (hi.div_const (R.P ε x)).continuousAt (F.open_regular.mem_nhds ht)
  rw [quotient,← mul_div_assoc,← add_div,div_lt_div_iff_of_pos_right hu]
  have h := D.strict_rate R F he ht hx hh (Real.sqrt_pos.mp hv) hm
  apply (mul_lt_mul_iff_right₀ hv).mp
  rw [mul_add,mul_div_cancel₀ _ hv.ne']
  rw [← D.amp_sq] at h
  linarith only [h]

theorem amplitude (R : Envelope α k K) (F : Flow α k K l r)
    (ht : t ∈ Icc l r) (hx : x ∈ levels) :
    clock R.γ l t*D.amp (F.g t) x ≤ D.threshold R*F.budget R.γ t*(1+R.δ*power α x) := by
  apply ge_of_tendsto (tendsto_const_nhds.mul (R.P_limit x))
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  have hh := D.amp_decay R F he t ht x hx
  rwa [quotient,← mul_div_assoc,div_le_iff₀ (R.P_pos he.le (levels_open hx))] at hh

end Scales

end Mix

end PeriodicFronts

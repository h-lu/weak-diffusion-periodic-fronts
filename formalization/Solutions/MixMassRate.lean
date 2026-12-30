module
public import Solutions.MixTestBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differential inequality for the truncated mass including the exact boundary costs
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

variable (R : Envelope α k K) (D₀ : Scales k K) (F : Flow α k K l r)

theorem speed_total (he : 0 < e) (ht : t ∈ F.regular) (hb : b ∈ levels) :
    total α b (speed F e t) ≤ -(4*R.γ)*amount F e b t + 21*K*e +
      2*K*levelSup α (F.g t) b + 2*|F.V t 0| + forcing F b t := by
  let c := 19*K*e+2*|F.V t 0|
  let G := deriv (deriv (smoothed F e t))
  have hc : ContinuousOn G openLevels :=
    (diff_smooth (diff_smooth (smooth_flux F he ht))).continuousOn
  have hj := (F.source ht).cont.abs
  have hi := total_mono (f := speed F e t) (g := fun x => G x+c+|F.j t x|)
    R.low.le hb (Radial.section_cont (speed_cont F he) ht)
    ((hc.add continuousOn_const).add hj) (fun _ hx => speed_le F he ht (level_between zero_level hb hx))
  rw [total_add α hb (f := fun x => G x+c) (hc.add continuousOn_const)
    (g := fun x => |F.j t x|) hj,total_add α hb hc (g := fun _ => c) continuousOn_const] at hi
  have hp := R.K_pos
  have hcv : 0 ≤ c := by unfold c; positivity
  have hh := total_const R.low.le hb hcv
  have hv := flux_total R F he ht hb
  unfold G c at hi
  unfold c at hh
  unfold forcing
  linarith only [hi,hh,hv]

theorem weighted_rate (he : 0 < e) (ht : t ∈ F.regular) (hb : b ∈ levels) :
    clock R.γ l t*total α b (speed F e t) ≤
      -(4*R.γ)*(clock R.γ l t*amount F e b t) + 21*K*clock R.γ l r*e +
      4*K*D₀.point R*F.budget R.γ t + clock R.γ l t*forcing F b t := by
  have hh := mul_le_mul_of_nonneg_left (speed_total R F he ht hb) (clock_pos R.γ l t).le
  have hm := mul_le_mul_of_nonneg_left (clock_mono R.decay.le ht.1.2.le l)
    (mul_pos R.K_pos he).le
  have hu := mul_le_mul_of_nonneg_left (D₀.point_le R F (F.incl ht) hb) R.K_pos.le
  linarith only [hh,hm,hu,D₀.trace_le R F ht]

end Kato

end Mix

end PeriodicFronts

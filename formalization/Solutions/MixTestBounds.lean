module
public import Solutions.MixTestMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Control of the forcing and both one-sided truncation errors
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

theorem total_add (α : ℝ) (hb : b ∈ levels) (hf : ContinuousOn f openLevels)
    (hg : ContinuousOn g openLevels) :
    total α b (fun x => f x+g x) = total α b f+total α b g := by
  unfold total
  simp_rw [mul_add]
  exact integral_add (test_int α hb hf) (test_int α hb hg)

theorem total_const (ha : 0 ≤ α) (hb : b ∈ levels) (hc : 0 ≤ c) :
    total α b (fun _ => c) ≤ c := by
  refine (setIntegral_mono_on (test_int α hb (f := fun _ => c) continuousOn_const)
    (integrable hb (f := fun _ => c) continuousOn_const) measurableSet_Icc
    fun _ hx => mul_le_of_le_one_left hc (test_one ha hb (level_between zero_level hb hx))).trans ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le hb.1,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_left hc hb.2.le

theorem total_abs (hb : b ∈ levels) (hg : Slice α g) :
    total α b (fun x => |g x|) ≤ levelSize α g := by
  have hs : Icc 0 b ⊆ levels := level_between zero_level hb
  exact (setIntegral_mono_on (test_int α hb hg.cont.abs) (hg.finite.1.mono_set hs)
    measurableSet_Icc (fun _ _ => mul_le_mul_of_nonneg_right
      (test_le α hb _) (abs_nonneg _))).trans (partial_mass hg.finite hs)

theorem soften (ha : 0 ≤ α) (he : 0 < e) (hb : b ∈ levels) (hg : Slice α g) :
    total α b (H e g) ≤ levelSize α g+e := by
  refine (total_mono ha hb (H_cont e hg.cont)
    (g := fun x => |g x| + e) (hg.cont.abs.add continuousOn_const)
    (fun _ _ => soft_upper he _)).trans ?_
  rw [total_add α hb (f := fun x => |g x|) hg.cont.abs (g := fun _ => e) continuousOn_const]
  exact add_le_add (total_abs hb hg) (total_const ha hb he.le)

theorem forcing_le (F : Flow α k K l r) (hb : b ∈ levels) (ht : t ∈ F.regular) :
    forcing F b t ≤ F.J t := total_abs hb (F.source ht)

theorem flux_total (R : Envelope α k K) (F : Flow α k K l r) (he : 0 < e)
    (ht : t ∈ F.regular) (hb : b ∈ levels) :
    total α b (deriv (deriv (smoothed F e t))) ≤
      2*K*(levelSup α (F.g t) b+e) + -(4*R.γ)*amount F e b t := by
  refine (flux_parts F he ht hb).trans (add_le_add_right ?_ _)
  rw [amount,total,← integral_const_mul]
  have hu := (diff_smooth (diff_smooth (test_smooth α b))).continuousOn
  exact setIntegral_mono_on (integrable hb (hu.mul (smooth_flux F he ht).continuousOn))
    ((test_int α hb (H_cont e (F.slice (F.incl ht)).cont)).const_mul _)
    measurableSet_Icc (fun _ hx => bend_le R F he ht hb hx)

end Kato

end Mix

end PeriodicFronts

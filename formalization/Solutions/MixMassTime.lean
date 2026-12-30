module
public import Solutions.MixMassHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Truncated mass decay on the closed strip and removal of the smoothing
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

theorem amount_le (he : 0 < e) (hb : b ∈ levels) (ht : t ∈ Icc l r) :
    clock R.γ l t*amount F e b t ≤ factor R D₀*F.budget R.γ t+buffer R l r*e := by
  let S := ({(0:ℝ)} : Set ℝ)
  let V := fun u (_ : ℝ) => amount F e b u
  have hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S) :=
    (amount_cont F e hb).comp continuousOn_fst (fun _ hu => hu.1)
  have hu : Captured l r S V := fun _ _ =>
    ⟨S,isCompact_singleton,Subset.rfl,fun _ _ _ hx _ => hx⟩
  refine F.compare R.decay.le (factor_pos R D₀).le (mul_pos (buffer_pos R l r) he).le
    hc hu (fun _ _ => start_cost R D₀ F he hb) ?_ t ht 0 (mem_singleton _)
  intro u hs x _ hh _
  exact ⟨_,forcing F b,amount_time F he hb hs,
    (forcing_cont F hb).continuousAt (F.open_regular.mem_nhds hs),
      fun _ hv => source_cost R D₀ F hb hv,amount_high R D₀ F he hs hb hh⟩

theorem truncated (hb : b ∈ levels) (ht : t ∈ Icc l r) :
    clock R.γ l t * total α b (fun y => |F.g t y|) ≤ factor R D₀*F.budget R.γ t := by
  have h : Tendsto (fun e => factor R D₀*F.budget R.γ t+buffer R l r*e) (𝓝[>] 0)
      (𝓝 (factor R D₀*F.budget R.γ t)) := by
    have hc : Continuous (fun e => factor R D₀*F.budget R.γ t+buffer R l r*e) := by fun_prop
    simpa only [mul_zero,add_zero] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with e he
  have hc := (F.slice ht).cont
  have hh := total_mono R.low.le hb (f := fun y => |F.g t y|) hc.abs (H_cont e hc)
    (fun _ _ => soft_abs _ _)
  exact (mul_le_mul_of_nonneg_left hh (clock_pos R.γ l t).le).trans
    (amount_le R D₀ F he hb ht)

end Kato

end Mix

end PeriodicFronts

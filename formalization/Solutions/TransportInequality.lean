module
public import Solutions.TransportEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A weighted estimate on the line including the initial trace
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

theorem Drift.estimate (d : Drift ε h β j) (w : Test W P)
    (hb : Budget ε T D h β j W P) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ T) :
    amount W h t - amount W h s ≤ (t-s)*D := by
  obtain ⟨C,hc⟩ := d.limits w hs t
  have h₁ := (d.amount_lim w (hs.trans_le hst)).sub (d.amount_lim w hs)
  have h₂ := ((d.end_sum hs hst).const_mul C).add_const ((t-s)*D)
  rw [mul_zero,zero_add] at h₂
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact d.absolute w hb hs hst ht hc (neg_le_self hR)

theorem Drift.from_zero (d : Drift ε h β j) (w : Test W P)
    (hb : Budget ε T D h β j W P) (ht : t ∈ Ioc (0:ℝ) T)
    (h₀ : Tendsto (amount W h) (𝓝[>] 0) (𝓝 a)) :
    amount W h t ≤ a + t*D := by
  have hh := (tendsto_const_nhds (x := amount W h t)).sub h₀
  have hg := ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_sub t).mul_const D
  rw [sub_zero] at hg
  rw [add_comm,← sub_le_iff_le_add]
  refine le_of_tendsto_of_tendsto hh hg ?_
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.1)] with s hs hs'
  exact d.estimate w hb hs hs' ht.2

end Transport

end Attract

end PeriodicFronts

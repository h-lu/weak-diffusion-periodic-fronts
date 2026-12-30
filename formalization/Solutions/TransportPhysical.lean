module
public import Solutions.TransportTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The weighted drift inequality for any two actual continuous physical paths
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

def probe (d ν : ℝ) (R : ℝ → ℝ) : ST := fun t x => cut ν (R t) (x-d)

open Transport
variable {h β j P : ST} {Z : ℝ → X d} {R : ℝ → ℝ}

theorem amount_eq {f : ℝ → ℝ} (hr : h t =ᵐ[volume] deltaN p q) :
    amount (probe d ν f) h t = bulk ν (f t) p q := by
  apply integral_congr_ae
  filter_upwards [hr] with x hx
  simp only [probe,hx]

theorem probe_estimate (hd : Drift ε h β j) (hw : Test (probe d ν R) P)
    (hb : Budget ε T D h β j (probe d ν R) P)
    (hy : ContinuousWithinAt Y (Ici 0) 0) (hz : ContinuousWithinAt Z (Ici 0) 0)
    (hr : ContinuousWithinAt R (Ici 0) 0)
    (he : ∀ t, 0 < t → h t =ᵐ[volume] deltaN (Y t) (Z t)) (ht : t ∈ Icc (0:ℝ) T) :
    bulk ν (R t) (Y t) (Z t) ≤ bulk ν (R 0) (Y 0) (Z 0) + t*D := by
  rcases ht.1.eq_or_lt with ht₀|ht₀
  · rw [← ht₀,zero_mul,add_zero]
  have hh : Tendsto (amount (probe d ν R) h) (𝓝[>] 0)
      (𝓝 (bulk ν (R 0) (Y 0) (Z 0))) := by
    refine (bulk_tendsto (hy.mono Ioi_subset_Ici_self) (hz.mono Ioi_subset_Ici_self)
      (hr.mono Ioi_subset_Ici_self) ν).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    exact (amount_eq (he u hu)).symm
  rw [← amount_eq (he t ht₀)]
  exact hd.from_zero hw hb ⟨ht₀,ht.2⟩ hh

end Attract

end PeriodicFronts

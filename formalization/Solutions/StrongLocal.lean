module
public import Solutions.StrongBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform Lipschitz dependence from time zero on a short segment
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

theorem segment_short (hc : RegularPeriodic ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hb : FluxBound Φ K) (hk : 0 < K) (ht : 0 < T) :
    ∃ τ ∈ Ioc (0:ℝ) T, ∃ L > (0:ℝ), ∃ ρ > (0:ℝ), SegmentLipschitz (evolveX hε hη) Φ τ L ρ := by
  obtain ⟨τ,hτ,he⟩ := short_cost hε hk ht
  obtain ⟨C,hC,hbase⟩ := base_bound hc hε hη hτ.1.le
  let ρ := min 1 ((1/4)/(C+3))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨τ,hτ,2*(C+3),by positivity,ρ,hρ,?_⟩
  intro p s hp t ht'
  have h₁ := base_le p (Φ s)
  have hi := h₁.trans (hp.trans (min_le_left _ _))
  have ha : (C+3)*dist p (Φ s) ≤ 1/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hp.trans (min_le_right _ _))
  have hz : dist (evolveX hε hη (base p) 0) (Φ (s+0)) ≤ (C+3)*dist p (Φ s) := by
    rw [evolveX_zero,add_zero]
    exact le_mul_of_one_le_left dist_nonneg (by linarith)
  rw [mul_assoc]
  refine absorb hτ.1.le (segment_cont hε hη hc p s τ) hz (by positivity) ha ?_ t ht'
  intro a hu D hn hd hm
  have hjet := jet_update hε hη hc hb hk hu.1 hd hm (sweep_orders hε hu.1 p (Φ s))
  have hsmall := mul_le_mul_of_nonneg_right (he a hu) hn
  have hmass := (hbase p s hi a (Ioc_subset_Icc_self hu)).trans
    (mul_le_mul_of_nonneg_left h₁ hC.le)
  rw [dist_regular (evolveX _ _ _ _)]
  linarith only [hjet,hsmall,hmass,jet_le p (Φ s)]

end Strong

end Attract

end PeriodicFronts

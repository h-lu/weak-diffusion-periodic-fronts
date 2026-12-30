module
public import Solutions.CappedNearest
public import Solutions.OrbitBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sufficiency of an unweighted bound at the fixed sampling period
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

def trackingCost (L K C : ℝ) := max (L*K*C) (K*C)

theorem Nearest.track (h : Nearest T L s Y Φ θ)
    (f : Flight ν T κ K ρ U Φ) (hy : Follows U Y) (hl : 0 < L) (hg : 0 < γ)
    (hc : 1 ≤ C) (hi : C*dist (Y 0) (Φ s) ≤ ρ)
    (hs : ∀ j : ℕ, distZero (Samples Y T j) Φ ≤ C*envelope ν γ (j*T) (Y 0) (Φ s)) :
    Tracked ν γ T (trackingCost L K C) Y Φ θ (Φ s) := by
  have hd := h.at_step f.pos hc hs
  have hn (j : ℕ) : dist (Samples Y T j) (Φ (θ j)) ≤ ρ :=
    (hd j).trans ((mul_le_mul_of_nonneg_left
      (envelope_le_dist f.pos hg _ _ (mul_nonneg (Nat.cast_nonneg _) f.span.le))
      (zero_le_one.trans hc)).trans hi)
  refine ⟨congrArg Φ h.start,fun j => ?_,fun j a ha => ?_⟩
  · have he := (h.change f hy hl (hn j)).trans
      (mul_le_mul_of_nonneg_left (hd j) (mul_pos hl f.constant).le)
    rw [← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (envelope_nonneg _ _ _ _ _))
  have hh := (f.localDist _ _ (hn j) _ ha).trans
    (mul_le_mul_of_nonneg_left (hd j) f.constant.le)
  rw [hy.sample f.span j ha.1,← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (envelope_nonneg _ _ _ _ _))

theorem Flight.of_discrete (f : Flight ν T κ K ρ U Φ)
    (hf : Flow ε η U) (hp : RegularPeriodic ε η Φ) (hl : 0 < L) (hr : Rephase L Φ)
    (hc : 1 ≤ C) (hg : 0 < γ) (hδ : 0 < δ) (hm : γ*T < κ)
    (he : Discrete ν γ T C δ U Φ) : OrbitBounds U Φ := by
  have hC := zero_lt_one.trans_le hc
  have hB : 0 < trackingCost L K C := (mul_pos f.constant hC).trans_le (le_max_right _ _)
  have hh : Tracking ν γ T (trackingCost L K C) (min δ (ρ/C)) U Φ := by
    intro s p hd
    obtain ⟨θ,h⟩ := hr.choose T s (U (base p))
    refine ⟨θ,h.track f (follows hf p) hl hg hc ?_ ?_⟩
    · rw [((hf.1 (base p)).1.2.2 p rfl).1,mul_comm]
      exact (le_div_iff₀ hC).mp (hd.trans (min_le_right _ _))
    rw [((hf.1 (base p)).1.2.2 p rfl).1]
    exact he s p (hd.trans (min_le_left _ _))
  obtain ⟨B,R,hb,hR,h₁,h₂⟩ := f.physical hf hp hh hB hg
    (lt_min hδ (div_pos f.radius hC)) hm
  exact ⟨B,ν,γ,R,R,hb,f.pos,hg,hR,hR,h₁,h₂⟩

end Attract

end PeriodicFronts

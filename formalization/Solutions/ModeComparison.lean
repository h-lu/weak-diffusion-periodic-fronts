module
public import Solutions.ModeShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A left derivative comparison for primitives on the open level interval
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


theorem capture_sqrt (h : ∀ t ∈ Icc l r, ∀ x ∈ openLevels, n t x ≤ C * √(B x)) :
    Mix.Captured l r openLevels n := by
  intro δ hδ
  refine ⟨Icc (-1:ℝ) 1 ∩ {x | δ ≤ C * √(B x)},
    isCompact_Icc.inter_right (isClosed_le continuous_const
      (continuous_const.mul B_cont.sqrt)),?_,fun t ht x hx he =>
        ⟨Ioo_subset_Icc_self hx,he.trans (h t ht x hx)⟩⟩
  rintro x ⟨hx,hx'⟩
  rcases closed_level_cases hx with hy|⟨_,hy⟩
  · exact hy
  change δ ≤ C*√(B x) at hx'
  rw [hy,sqrt_zero,mul_zero] at hx'
  exact (hδ.not_ge hx').elim

theorem second_max (hf : Mix.Smooth f) (hx : x ∈ openLevels)
    (hm : ∀ y ∈ openLevels, f y ≤ f x) : deriv (deriv f) x ≤ 0 := by
  have hu : IsLocalMax f x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hm y hy
  have hd : ∀ᶠ y in 𝓝 x, HasDerivAt f (deriv f y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using Mix.diff hf hy
  exact (spatial_max_sign hu hd (Mix.twice hf hx)).2

theorem primitive_compare (hc : ContinuousOn (Function.uncurry n) (Icc l r ×ˢ openLevels))
    (hb : ∀ t ∈ Icc l r, ∀ x ∈ openLevels, n t x ≤ C * √(B x))
    (h₀ : ∀ x ∈ openLevels, n l x ≤ 0)
    (hd : ∀ t ∈ Ioo l r, ∀ x ∈ openLevels, 0 < n t x →
      Mix.Smooth (n t) ∧ ∃ v, HasDerivWithinAt (fun u => n u x) v (Iic t) t ∧
        (deriv (deriv (n t)) x ≤ 0 → v < 0)) :
    ∀ t ∈ Icc l r, ∀ x ∈ openLevels, n t x ≤ 0 := by
  refine Mix.max_comparison (cuts := ∅) hc (capture_sqrt hb) h₀ ?_
  intro t ht x hx hp hm s hs hv
  obtain ⟨hf,v,he,hl⟩ := hd t ht.1 x hx hp
  exact (hl (second_max hf hx hm)).not_ge
    (deriv_left_sign hs (he.mono Icc_subset_Iic_self) hv)


end PastFlow

end Attract

end PeriodicFronts

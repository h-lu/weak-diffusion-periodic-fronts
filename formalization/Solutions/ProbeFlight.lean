module
public import Solutions.ProbeComparison
public import Solutions.CappedFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A one-period estimate from comparison on the original state space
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

theorem flight_of_comparison (hf : Flow ε η U) (hc : ClassicalOn ε η univ Φ)
    (hp : Function.Periodic Φ T) (ht : 0 < T) (hε : 0 < ε)
    (hν : 0 < ν) (hv : ν = edgeRate ε Φ T) (hl : 0 < L) (hρ : 0 < ρ)
    (htime : ∀ s t r, gapAt ν r (Φ s) (Φ t) ≤ exp (-r)*(C*|s-t|))
    (h : ∀ (p : X d) t, dist p (Φ t) ≤ ρ → ∃ n m₀,
      Comparison ε ν M K T (L*dist p (Φ t)) (U (base p)) (translates Φ t) n m₀) :
    ∃ V, Flight ν T (advance ε ν T) V ρ U Φ := by
  let V := max (max L C) (max (excursion ε ν M T) (overhead d ε ν M K T * L))
  have hL : L ≤ V := le_max_of_le_left (le_max_left _ _)
  have hC : C ≤ V := le_max_of_le_left (le_max_right _ _)
  have hH : excursion ε ν M T ≤ V := le_max_of_le_right (le_max_left _ _)
  have hD : overhead d ε ν M K T * L ≤ V := le_max_of_le_right (le_max_right _ _)
  have he : ∀ (p : X d) t, dist p (Φ t) ≤ ρ → ∀ a ∈ Icc (0:ℝ) T, ∀ r b,
      b ≤ motion ε ν (electric (translates Φ t)) a r 0 →
      gapAt ν r (U (base p) a) (Φ (t+a)) ≤ gapAt ν b p (Φ t) + exp (-r)*(V*dist p (Φ t)) := by
    intro p t h₀ a ha r b hb
    obtain ⟨n,m₀,hs⟩ := h p t h₀
    have hg := hs.endpoint ha r b hb
    rw [((hf.1 (base p)).1.2.2 p rfl).1,show translates Φ t 0 = Φ t by simp [translates],
      ← mul_assoc (overhead d ε ν M K T)] at hg
    exact hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hD dist_nonneg) (exp_pos _).le))
  refine ⟨V,hν,ht,advance_pos hε hν ht,hl.trans_le hL,hρ,?_,?_,?_,?_⟩
  · intro s t r
    exact (htime s t r).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _)) (exp_pos _).le)
  · intro p t h₀ a ha
    obtain ⟨n,m₀,hs⟩ := h p t h₀
    exact (hs.near a ha).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)
  · intro p t h₀ a ha r
    obtain ⟨n,m₀,hs⟩ := h p t h₀
    exact he p t h₀ a ha r _ ((sub_le_sub_left hH _).trans
      (motion_bound hs.field hε hν hs.cap hs.bound ha (left_mem_Icc.mpr ht.le) r))
  · intro p t h₀ r
    exact he p t h₀ T (right_mem_Icc.mpr ht.le) r _ (motion_full hc hp hε ht hv t r).symm.le

end Attract

end PeriodicFronts

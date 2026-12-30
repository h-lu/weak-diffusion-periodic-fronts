module
public import Solutions.ClockContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering an entire realized limit from its observation clock
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

/-- If the difference is spatially nonconstant at some terminal time,
the two contacts can be forced arbitrarily high relative to the penalty. -/
theorem high_peaks (hs : floorS d < sLow) (ho : Occurs d G) (ho' : Occurs d H)
    (hw : Speed w) {T : ℝ} (hn : ¬ SameShape (G T) (H T)) (ha : 0 < a) :
    ∃ δ > 0, ∃ t p q : ℝ, Peak δ (G t) (H t) p ∧ Peak δ (H t) (G t) q ∧
      a*δ ≤ below δ (G t) (H t) p + below δ (H t) (G t) q ∧
      0 ≤ 2*((G t).mean w p-(H t).mean w p)
        + 2*((H t).mean w q-(G t).mean w q) + δ := by
  obtain ⟨x,hx,y,hy,he⟩ : ∃ x ∈ levels, ∃ y ∈ levels,
      0 < ((G T).M x-(H T).M x) + ((H T).M y-(G T).M y) := by
    by_contra! h
    apply hn
    apply (ho.1 T).same (ho'.1 T)
    intro x hx
    have h₁ := h x hx 0 zero_level
    have h₂ := h 0 zero_level x hx
    simp only [Stationary.M_origin] at h₁ h₂
    linarith only [h₁,h₂]
  let ξ := a+1/arcWeight x+1/arcWeight y
  have hξ : 0 < ξ := add_pos (add_pos ha (one_div_pos.mpr
    (arcWeight_pos (levels_open hx)))) (one_div_pos.mpr (arcWeight_pos (levels_open hy)))
  let δ := (((G T).M x-(H T).M x)+((H T).M y-(G T).M y))/ξ
  have hδ : 0 < δ := div_pos he hξ
  have hi : score G H δ T (T,x,y) = a*δ := by
    have hd : δ*ξ = ((G T).M x-(H T).M x)+((H T).M y-(G T).M y) :=
      div_mul_cancel₀ _ hξ.ne'
    simp only [score,below,div_eq_mul_one_div δ]
    unfold ξ at hd
    linarith only [hd]
  obtain ⟨_,_,h⟩ := bounds_of_occurs hs ho
  obtain ⟨_,_,h'⟩ := bounds_of_occurs hs ho'
  have hh := attain h h' hw (ho.averaged hs hw) (ho'.averaged hs hw) hδ hx hy T
    (by rw [hi]; exact mul_pos ha hδ)
  rw [hi] at hh
  exact ⟨δ,hδ,hh⟩

end Entire

open Entire

/-- Equality of the observed Jacobian at every time is sufficient to
identify all four components of a realized limiting shape. -/
theorem entire_iff_clock {d : ℝ} {G H : ℝ → Shape} {w : ℝ → ℝ}
    (hs : floorS d < sLow) (hw : Speed w) (ho : Occurs d G) (ho' : Occurs d H) :
    (∀ t, SameShape (G t) (H t)) ↔ (∀ t, EqOn (G t).j (H t).j band) := by
  refine ⟨fun h t => (h t).jac,fun hj T => ?_⟩
  by_contra hn
  obtain ⟨k,M,c,hf⟩ := frames hs ho ho'
  have hp := threshold_pos (hf T).1.upper (hf T).1.coeff
  obtain ⟨δ,hδ,t,p,q,hx,hy,ha,hr⟩ := high_peaks hs ho ho' hw hn
    (mul_pos (by norm_num : (0:ℝ)<2) hp)
  exact (common_contact (hf t).1 (hf t).2 hw (hj t) hδ hx hy hr).not_ge ha

theorem zero_entire {G H : ℝ → Shape} {w : ℝ → ℝ}
    (hw : Speed w) (ho : Occurs 0 G) (ho' : Occurs 0 H) :
    ∀ t, SameShape (G t) (H t) := by
  have hs : floorS 0 < sLow := by simpa [floorS] using threshold_order.1
  exact (entire_iff_clock hs hw ho ho').mpr fun t => zero_clock (ho.1 t) (ho'.1 t)

namespace Entire

end Entire

end PeriodicFronts

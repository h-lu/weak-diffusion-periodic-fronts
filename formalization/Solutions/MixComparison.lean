module
public import Solutions.MixClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A comparison theorem with integrable source and no smoothness at cuts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

variable {E : Type*} [TopologicalSpace E] {S : Set E} {V : ℝ → E → ℝ}

theorem compare_credit (hl : l ≤ r) (hγ : 0 ≤ γ)
    (hi : IntegrableOn f (Icc l r)) (hf : ∀ u ∈ Icc l r, 0 ≤ f u) (hb : 0 ≤ b)
    (hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S)) (hu : Captured l r S V)
    (h₀ : ∀ x ∈ S, V l x ≤ b)
    (hd : ∀ t ∈ times l r cuts, ∀ x ∈ S, credit l b f t < clock γ l t * V t x →
      (∀ z ∈ S, V t z ≤ V t x) → ∃ (v : ℝ) (h : ℝ → ℝ),
      HasDerivAt (fun u => V u x) v t ∧ ContinuousAt h t ∧
      (∀ᶠ u in 𝓝 t, clock γ l u*h u ≤ f u) ∧ γ*V t x+v < h t) :
    ∀ t ∈ Icc l r, ∀ x ∈ S, clock γ l t*V t x ≤ credit l b f t := by
  let W := fun t x => clock γ l t*V t x-credit l b f t
  have hp (s : ℝ) (hs : s ∈ Icc l r) := credit_nonneg hb hf hs
  have ha (x : E) (hx : x ∈ S) : W l x ≤ 0 := by
    unfold W
    rw [clock_left,one_mul,credit_left]
    exact sub_nonpos.mpr (h₀ x hx)
  suffices hh : ∀ t ∈ Icc l r, ∀ x ∈ S, W t x ≤ 0 from
    fun t ht x hx => sub_nonpos.mp (hh t ht x hx)
  refine max_comparison (cuts := cuts) (strip_weigh hc (credit_cont hl hi b) γ)
    (hu.weigh hγ hp) ha ?_
  intro t ht x hx hp' hm s hs hv
  have hz (z : E) (hz : z ∈ S) : V t z ≤ V t x :=
    (mul_le_mul_iff_right₀ (clock_pos γ l t)).mp (sub_le_sub_iff_right (credit l b f t) |>.mp (hm z hz))
  obtain ⟨p,h,hp,hc,he,hl⟩ := hd t ht x hx (sub_pos.mp hp') hz
  exact no_past_max hi ht.1 (clock_product hp γ l) hs hv
    (((clock_cont γ l).continuousAt).mul hc) he
      (mul_lt_mul_of_pos_left hl (clock_pos γ l t))

end Mix

end PeriodicFronts

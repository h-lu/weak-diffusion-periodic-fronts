module
public import Solutions.PastDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Passing to the coupled linearized system on the full time axis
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

variable {U₀ : ℕ → Vector} {E A : ℕ → ℝ → ℝ} {N₁ N₂ : ℕ → ST}

structure Vector.Linear (V : Vector) (ε η : ℝ) (f : ℝ → ℝ) (n : ST) : Prop where
  charge : Continuous V.e
  mass : Continuous (Function.uncurry V.G)
  first : Continuous (Function.uncurry V.h)
  second : Continuous (Function.uncurry V.k)
  law : ∀ t, V.Law ε η f f n n t

theorem Controlled.rateE (h : Controlled U₀) (he : Joint E f) (ha : Joint A f) (η : ℝ) :
    Joint (fun i => (U₀ i).rateE η (E i) (A i)) ((Vector.limit U₀).rateE η f f) := by
  intro t
  have hc : Continuous (Function.uncurry cubicSlope) := by
    unfold cubicSlope Function.uncurry
    fun_prop
  have hr := (hc.tendsto (f t,f t)).comp ((he t).prodMk_nhds (ha t))
  exact tendsto_const_nhds.mul ((hr.mul (h.field_along tendsto_fst tendsto_snd)).sub
    (h.mass_along tendsto_fst tendsto_snd tendsto_const_nhds))

theorem Controlled.rateG (h : Controlled U₀) (he : Joint E f)
    (hn : Joint (fun i t => N₁ i t x) (fun t => n t x))
    (hm : Joint (fun i t => N₂ i t x) (fun t => n t x)) (ε : ℝ) :
    Joint (fun i t => (U₀ i).rateG ε (E i) (N₁ i) (N₂ i) t x)
      (fun t => (Vector.limit U₀).rateG ε f n n t x) := by
  intro t
  have hh : Tendsto (fun z : ℕ × ℝ => F (E z.1 z.2)) (horizon ×ˢ 𝓝 t) (𝓝 (F (f t))) :=
    tendsto_const_nhds.mul (he t)
  exact ((tendsto_const_nhds.mul (h.second_along tendsto_fst tendsto_snd tendsto_const_nhds)).add
    ((hh.mul ((tendsto_const_nhds.sub (hn t)).sub (hm t))).mul
      (h.first_along tendsto_fst tendsto_snd tendsto_const_nhds))).add
        ((tendsto_const_nhds.mul (h.field_along tendsto_fst tendsto_snd)).mul
          ((hm t).mul (tendsto_const_nhds.sub (hm t))))

theorem Controlled.linear (h : Controlled U₀) (he : Joint E f) (ha : Joint A f)
    (hn : ∀ x, Joint (fun i t => N₁ i t x) (fun t => n t x))
    (hm : ∀ x, Joint (fun i t => N₂ i t x) (fun t => n t x))
    (hl : ∀ t, ∀ᶠ z : ℕ × ℝ in horizon ×ˢ 𝓝 t,
      (U₀ z.1).Law ε η (E z.1) (A z.1) (N₁ z.1) (N₂ z.1) z.2) :
    (Vector.limit U₀).Linear ε η f n := by
  obtain ⟨hG,hh,hk⟩ := h.spatial
  refine ⟨h.charge,hG,hh,hk,fun t => ⟨?_,?_,fun x => (h.derivs t x).1,fun x => (h.derivs t x).2⟩⟩
  · exact (h.rateE he ha η).derivative (F := fun i => (U₀ i).e) h.field
      ((hl t).mono fun _ hi => hi.electric)
  · intro x
    exact (h.rateG he (hn x) (hm x) ε).derivative (F := fun i u => (U₀ i).G u x)
      (fun u => h.mass u x) ((hl t).mono fun _ hi => hi.mass x)

end PastFlow

end Attract

end PeriodicFronts

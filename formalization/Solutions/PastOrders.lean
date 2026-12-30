module
public import Solutions.PastPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Iterating heat regularity for the linearized flux to every spatial order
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

structure Order (ε : ℝ) (e : ℝ → ℝ) (u : ST) (i : ℕ) : Prop where
  strips : ∀ j ≤ i, OnStrips (spaceJet u j)
  dx : ∀ j < i, SpatialDeriv (spaceJet u j) (spaceJet u (j+1))
  heat : ∃ g, Term e u i g ∧ Restarts ε (spaceJet u i) g

theorem Order.succ (h : Order ε f n i) (hε : 0 < ε) (hf : ContinuousOn f (Ioi 0)) :
    Order ε f n (i+1) := by
  obtain ⟨v,hv,he⟩ := h.heat
  have hu := h.strips i le_rfl
  have ha := hv.strips hf h.strips
  obtain ⟨hs,hd⟩ := he.smooth hε hu ha (hv.increments hf h.strips h.dx)
  rw [← spaceJet_succ] at hs hd
  have hb : ∀ j ≤ i+1, OnStrips (spaceJet n j) := by
    intro j hj
    rcases hj.eq_or_lt with rfl|hl
    · exact hs
    exact h.strips j (Nat.le_of_lt_succ hl)
  have hx : ∀ j ≤ i, SpatialDeriv (spaceJet n j) (spaceJet n (j+1)) := by
    intro j hj
    rcases hj.eq_or_lt with rfl|hl
    · exact hd
    exact h.dx j hl
  obtain ⟨w,hw,hg⟩ := hv.derivative hx
  exact ⟨hb,fun j hj => hx j (Nat.le_of_lt_succ hj),w,hw,
    he.deriv hε hu ha hs (hw.strips hf hb) hd hg⟩

def Regular (ε : ℝ) (e : ℝ → ℝ) (n : ST) := ∀ i : ℕ, Order ε e n i

theorem regular (hε : 0 < ε) (hf : ContinuousOn f (Ioi 0))
    (hn : OnStrips n) (hm : Term f n 0 m₀) (he : Restarts ε n m₀) :
    Regular ε f n := by
  intro i
  induction i with
  | zero =>
    exact ⟨fun j hj => by rwa [Nat.eq_zero_of_le_zero hj,spaceJet_zero],
      fun _ hj => absurd hj (Nat.not_lt_zero _),m₀,hm,he⟩
  | succ _ ih => exact ih.succ hε hf

namespace Regular
variable (h : Regular ε f n)
include h

theorem strips (i : ℕ) : OnStrips (spaceJet n i) := (h i).strips i le_rfl
theorem dx (i : ℕ) : SpatialDeriv (spaceJet n i) (spaceJet n (i+1)) :=
  (h (i+1)).dx _ (Nat.lt_succ_self i)

theorem spatial (i : ℕ) : SpatialRegular (spaceJet n i) := by
  have h₁ := h.strips (i+1)
  have h₂ := h.strips (i+2)
  have hd := h.dx i
  have he := h.dx (i+1)
  simp only [spaceJet_succ] at h₁ h₂ hd he
  exact ⟨h.strips i,h₁,h₂,hd,he⟩

theorem time (hε : 0 < ε) (hf : ContinuousOn f (Ioi 0)) (i : ℕ) :
    ∃ v, Term f n (i+2) v ∧
      ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r => spaceJet n i r x) (v t x) t := by
  obtain ⟨v,hv,he⟩ := (h i).heat
  obtain ⟨w,hw,hd⟩ := hv.derivative (fun j _ => h.dx j)
  refine ⟨_,(hw.mono (Nat.le_succ _)).add
    ((Term.const ε).mul (.state (le_refl (i+2)))),?_⟩
  intro t ht x
  rw [spaceJet_succ n (i+1),spaceJet_succ n i]
  exact he.classical_of_flux hε (h.spatial i) (hv.strips hf (h i).strips)
    (hw.strips hf (h (i+1)).strips) hd ht x

theorem joint_succ (hε : 0 < ε) (hf : ContDiffOn ℝ (i:ℕ∞ω) f (Ioi 0))
    (hu : ∀ j, ContDiffOn ℝ (i:ℕ∞ω) (Function.uncurry (spaceJet n j)) forwardStrip)
    (j : ℕ) : ContDiffOn ℝ ((i+1:ℕ):ℕ∞ω) (Function.uncurry (spaceJet n j)) forwardStrip := by
  obtain ⟨v,hv,hd⟩ := h.time hε hf.continuousOn j
  exact contDiffOn_of_partials (isOpen_Ioi.prod isOpen_univ)
    (fun z hz => hd _ hz.1 z.2) (fun z hz => h.dx j _ hz.1 z.2) (hv.joint hf hu) (hu (j+1))

end Regular

end PastFlow

end Attract

end PeriodicFronts

module
public import Solutions.PastCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating a current with smooth coefficients and a varying scalar input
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

inductive Term (e : ℝ → ℝ) (u : ST) (i : ℕ) : ST → Prop where
  | coeff {v : ST} (hv : Coefficient v) : Term e u i v
  | input : Term e u i (fun t _ => e t)
  | state {j : ℕ} (hj : j ≤ i) : Term e u i (spaceJet u j)
  | add {v w : ST} (hv : Term e u i v) (hw : Term e u i w) : Term e u i (v+w)
  | sub {v w : ST} (hv : Term e u i v) (hw : Term e u i w) : Term e u i (v-w)
  | mul {v w : ST} (hv : Term e u i v) (hw : Term e u i w) : Term e u i (v*w)

namespace Term
variable {u₀ v₀ : ST}

theorem const (a : ℝ) : Term f u₀ i (fun _ _ => a) := .coeff (.const a)

theorem mono (h : Term f u₀ i v₀) (hi : i ≤ j) : Term f u₀ j v₀ := by
  induction h with
  | coeff h => exact .coeff h
  | input => exact .input
  | state h => exact .state (h.trans hi)
  | add _ _ a b => exact .add a b
  | sub _ _ a b => exact .sub a b
  | mul _ _ a b => exact .mul a b

theorem derivative (h : Term f u₀ i v₀)
    (hd : ∀ j ≤ i, SpatialDeriv (spaceJet u₀ j) (spaceJet u₀ (j+1))) :
    ∃ w : ST, Term f u₀ (i+1) w ∧ SpatialDeriv v₀ w := by
  induction h with
  | coeff h => exact ⟨_,.coeff h.dx,h.deriv⟩
  | input => exact ⟨_,const 0,fun t _ x => hasDerivAt_const x (f t)⟩
  | state h => exact ⟨_,.state (Nat.succ_le_succ h),hd _ h⟩
  | add _ _ a b =>
    obtain ⟨_,ha,da⟩ := a
    obtain ⟨_,hb,db⟩ := b
    exact ⟨_,ha.add hb,fun t ht x => (da t ht x).add (db t ht x)⟩
  | sub _ _ a b =>
    obtain ⟨_,ha,da⟩ := a
    obtain ⟨_,hb,db⟩ := b
    exact ⟨_,ha.sub hb,fun t ht x => (da t ht x).sub (db t ht x)⟩
  | mul h₁ h₂ a b =>
    obtain ⟨_,ha,da⟩ := a
    obtain ⟨_,hb,db⟩ := b
    exact ⟨_,(ha.mul (h₂.mono (Nat.le_succ _))).add ((h₁.mono (Nat.le_succ _)).mul hb),
      fun t ht x => (da t ht x).mul (db t ht x)⟩

theorem strips (h : Term f u₀ i v₀) (hf : ContinuousOn f (Ioi 0))
    (hb : ∀ j ≤ i, OnStrips (spaceJet u₀ j)) : OnStrips v₀ := by
  induction h with
  | coeff h => exact h.strips 0
  | input => exact .coeff hf
  | state h => exact hb _ h
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

theorem increments (h : Term f u₀ i v₀) (hf : ContinuousOn f (Ioi 0))
    (hb : ∀ j ≤ i, OnStrips (spaceJet u₀ j))
    (hd : ∀ j < i, SpatialDeriv (spaceJet u₀ j) (spaceJet u₀ (j+1))) :
    FluxIncrements (spaceJet u₀ i) v₀ := by
  induction h with
  | coeff h => exact ((show OnStrips _ from h.dx.strips 0).lip_of_deriv h.deriv).increments _
  | input => exact .coeff _ _
  | @state j hj =>
    rcases hj.eq_or_lt with rfl|hl
    · exact .self _
    exact ((hb _ hl).lip_of_deriv (hd j hl)).increments _
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul h₁ h₂ a b => exact a.mul b (h₁.strips hf hb) (h₂.strips hf hb)

theorem joint (h : Term f u₀ i v₀) (hf : ContDiffOn ℝ (j:ℕ∞ω) f (Ioi 0))
    (hb : ∀ k, ContDiffOn ℝ (j:ℕ∞ω) (Function.uncurry (spaceJet u₀ k)) forwardStrip) :
    ContDiffOn ℝ (j:ℕ∞ω) (Function.uncurry v₀) forwardStrip := by
  induction h with
  | coeff h => exact (h.smooth.of_le (by simp)).contDiffOn
  | input => exact hf.comp contDiffOn_fst (fun _ ht => ht.1)
  | state => exact hb _
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

end Term

end PastFlow

end Attract

end PeriodicFronts

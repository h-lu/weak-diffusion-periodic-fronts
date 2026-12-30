module
public import Solutions.ResponseLineSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison on the full interior at a common spatial scale
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseLine
open Stationary TrialFlow RationalResponse MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D E : Weight} {J : ℝ}

def Scales (d : ℝ) (f : Shape) (w : ℝ → ℝ) (s t : ℝ) :=
  s ≤ TrialFlow.project d f w * Sweep.reach f ∧
  ∀ y ∈ Ico 0 (f.z sLow), t ≤ press f w y * Sweep.reach f

def Majorant (D : Weight) (c s t z : ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ t ∧ ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ u ≤ s*B z ∧ v ≤ t*B z ∧
    Fits (D.eval 0) (D.eval z) c s t u v

theorem rows (hc : Caps d f w J c) (hf : f.Valid d) (hw : Speed w)
    (hh : Scales d f w s t) (hz : 0 < z) (he : f.z sLow ≤ z)
    (h : Majorant D c s t z) (hi : E.eval = D.eval) :
    Rows d f w E E 0 := by
  obtain ⟨hs,ht,u,v,hu,hv,hu',hv',hF⟩ := h
  intro y hy
  have hy' := short (hf.level low_band) hy
  have hb := (B_pos (levels_open hy')).le
  have hm := hF.interior hz ⟨hy.1,hy.2.le.trans he⟩ hc.rate hs ht hu hv hu' hv'
  have h₁ := Residual.joint_row hc hf hw hy' (mul_nonneg hs hb) (mul_nonneg ht hb)
    (Residual.compare_end hy' le_rfl hs hh.1)
    (Residual.compare_end hy' le_rfl ht (hh.2 _ hy))
  rw [signed_abs,hi,zero_mul,add_zero]
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hm) (abs_nonneg _))
    (TraceCost.Ni_nonneg d f w))

end ResponseLine

end PeriodicFronts

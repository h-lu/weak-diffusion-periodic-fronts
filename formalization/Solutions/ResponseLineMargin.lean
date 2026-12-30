module
public import Solutions.ResponseLinePeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior pressure scales and a uniform boundary estimate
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

open CutCost

theorem above (hf : f.Valid d) (hw : Speed w)
    (hp : center d f w < TrialFlow.project d f w)
    (hs : s ≤ TrialFlow.project d f w * Sweep.reach f) : Scales d f w s s :=
  ⟨hs,fun _ hy => hs.trans (mul_le_mul_of_nonneg_right
    (project_above hf hw hp (Ico_subset_Icc_self hy)) (Sweep.reach_pos hf).le)⟩

theorem common (hp : Recur.Peak d w G)
    (hs : s ≤ TrialFlow.project d (G 0) w * Sweep.reach (G 0))
    (ht : t ≤ (1/Ceiling.scaled d)*Sweep.reach (G 0)) : Scales d (G 0) w s t := by
  have hf := hp.occurs.1 0
  refine ⟨hs,fun y hy => ht.trans (mul_le_mul_of_nonneg_right ?_ (Sweep.reach_pos hf).le)⟩
  exact (Ceiling.scaled_pressure hp.occurs hp.near.low hp.speed 0
    (short (hf.level low_band) hy)).le

theorem convex (hr : 0 < ρ) (hx : x ∈ Icc l r)
    (hl : ρ/2-l+l^2/ρ ≤ C) (hu : ρ/2-r+r^2/ρ ≤ C) :
    ρ/2-x+x^2/ρ ≤ C := by
  rcases le_total (l+x) ρ with h|h
  · refine le_trans ?_ hl
    apply le_of_mul_le_mul_right _ hr
    rw [add_mul,add_mul,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.1)]
  refine le_trans ?_ hu
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul,add_mul,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne']
  linarith only [mul_nonneg (by linarith only [h,hx.1,hx.2] : 0 ≤ x+r-ρ)
    (sub_nonneg.mpr hx.2)]

theorem margin (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hh : ∀ p ∈ uIcc (TrialFlow.project d f w) (press f w (f.z sLow)), 0 < p →
      m ≤ widthEnd d f w p)
    (hz : 1-f.z sLow ∈ Icc l r) (hρ : 0 < ρ) (hc : capLength d ≤ ρ)
    (h₁ : r-m/2 ≤ C) (h₂ : r/2 ≤ C)
    (h₃ : ρ/2-l+l^2/ρ ≤ C) (h₄ : ρ/2-r+r^2/ρ ≤ C)
    (hj : 0 ≤ J) (ha : C*J ≤ a) : Margin d f w J a := by
  intro p hp ht
  simp only [totalChange,W_edge hn hf hw ht]
  exact (mul_le_mul_of_nonneg_right
    (ObservedCut.interface (end_mem hn hf hw ht) (hf.level low_band)
      ((end_cap hn hf hw ht).trans hc) (hh p hp ht)
      (by linarith only [hz.2,h₁])
      (by linarith only [hz.2,h₂]) (convex hρ hz h₃ h₄)) hj).trans ha

end ResponseLine

end PeriodicFronts

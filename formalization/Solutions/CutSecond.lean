module
public import Solutions.CutPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided rank estimate for the second contribution at a projected pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def edgeRate (f : Shape) (l a b : ℝ) :=
  gain l (1-f.z sLow) (f.z sLow) * a + loss l (1-f.z sLow) (f.z sLow) * b

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem interface_rank (hx : x ∈ Icc 0 (f.z sLow)) (hp : 0 < p)
    (h : pointBand f w x a b) :
    2*(press f w (f.z sLow) - press f w x) * change d f w p (f.z sLow) ≤
      edgeRate f (widthEnd d f w p) a b * (TrialFlow.trial d f w).Ni^2 := by
  have hz := hf.level low_band
  have hc : ContinuousOn (oriented f w p x) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul (response_space hf hw hp)
  have hi := cut_difference (end_mem hn hf hw hp).1 (sub_pos.mpr hz.2)
    (Ico_subset_Icc_self hz) hc
    (fun _ hy => (point_interval hn hf hw hr hx hp hy h).1)
    (fun _ hy => (point_interval hn hf hw hr hx hp hy h).2)
  unfold oriented at hi
  rw [apply_scale,apply_scale] at hi
  rw [change,apply_primitive hf hw hp (right_mem_Icc.mpr hz.2.le),
    apply_primitive hf hw hp (left_mem_Icc.mpr hz.2.le),W_edge hn hf hw hp,edgeRate]
  unfold widthEnd at *
  linarith only [hi]

theorem second_rank (hx : x ∈ Icc 0 (f.z sLow)) (he : press f w x = project d f w)
    (h : pointBand f w x a b) :
    ∃ p ∈ uIcc (project d f w) (press f w (f.z sLow)), 0 < p ∧
      2 * (TrialFlow.trial d f w).second ≤
        edgeRate f (widthEnd d f w p) a b * (TrialFlow.trial d f w).Ni^2 := by
  obtain ⟨p,hp,h₀,hh⟩ := second_mean hn hf hw
  refine ⟨p,hp,h₀,?_⟩
  rw [hh,← he,← mul_assoc]
  exact interface_rank hn hf hw hr hx h₀ h

theorem second_upper (hx : x ∈ Icc 0 (f.z sLow)) (he : press f w x = project d f w)
    (h : pointBand f w x a b) (hC : ∀ p ∈ uIcc (project d f w) (press f w (f.z sLow)),
      0 < p → edgeRate f (widthEnd d f w p) a b ≤ C) :
    2 * (TrialFlow.trial d f w).second ≤ C * (TrialFlow.trial d f w).Ni^2 := by
  obtain ⟨p,hp,h₀,hh⟩ := second_rank hn hf hw hr hx he h
  exact hh.trans (mul_le_mul_of_nonneg_right (hC _ hp h₀) (sq_nonneg _))

theorem second_size (hx : x ∈ Icc 0 (f.z sLow)) (he : press f w x = project d f w) :
    2 * (TrialFlow.trial d f w).second ≤
      (2*ceiling f * √(diag (f.z sLow) x) * max (1-f.z sLow) (capLength d/2)) *
        (TrialFlow.trial d f w).Ni^2 := by
  refine second_upper hn hf hw hr hx he (point_limits hn hf hw x) ?_
  intro p _ hp
  have hl := end_mem hn hf hw hp
  have hq := interface_bound hl (hf.level low_band) (end_cap hn hf hw hp)
  have hg := ceiling_nonneg f
  unfold edgeRate
  rw [← add_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end CutCost

end PeriodicFronts

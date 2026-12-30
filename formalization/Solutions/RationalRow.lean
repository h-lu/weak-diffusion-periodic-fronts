module
public import Solutions.RationalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The response at each spatial level in terms of two scaled pressures
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def coeff (H C : ℝ) := 14/25*H+C

variable (hf : f.Valid d) (hw : Speed w) (h : ObservationRate.Family d f w H 0 C)

theorem coeff_nonneg (h : ObservationRate.Family d f w H 0 C) : 0 ≤ coeff H C :=
  add_nonneg (mul_nonneg (by norm_num) h.positive) h.gap

include hf hw h

theorem row (hy : y ∈ levels) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ TrialFlow.project d f w * (B y*reach f))
    (hv' : v ≤ press f w y * (B y*reach f)) :
    |firstRow d f w y| ≤ |press f w y - TrialFlow.project d f w| *
      (coeff H C * (TrialFlow.trial d f w).Ni) * factor u v := by
  have hp := project_pos (d := d) hf hw
  have hq := press_pos hf hw hy
  have hk := mul_pos (B_pos (levels_open hy)) (reach_pos hf)
  refine (oriented hp hq hk (TrialFlow.response_int hf hw hy hp hq) ?_).trans
    (mul_le_mul_of_nonneg_left (mono hu hv hu' hv')
      (mul_nonneg (abs_nonneg _) (mul_nonneg (coeff_nonneg h) (Ni_nonneg _ _ _))))
  intro t ht
  refine (response hf hw h (pos_interval hp hq ht) hy).trans_eq ?_
  dsimp only [coeff]
  ring

theorem clipped (hn : Near d) (hy : y ∈ levels) (hp : 0 < p) (he : p ≤ q)
    (hl : 0 < l) (hW : ∀ t ∈ Icc p q, l ≤ CutCost.widthEnd d f w t)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ p*(B y*reach f)) (hv' : v ≤ q*(B y*reach f)) :
    |ResponseChord.slice d f w p q y| ≤
      (q-p) * (cutWeight l y * (coeff H C * (TrialFlow.trial d f w).Ni)) * factor u v := by
  have hk := mul_pos (B_pos (levels_open hy)) (reach_pos hf)
  have hb := (cutWeight_mem hl hy.2.le).1
  have hi := ResponseChord.continuous_blend hn hf hw hp he hy
  have hc := mul_nonneg (coeff_nonneg h) (Ni_nonneg d f w)
  rw [← abs_of_nonneg (sub_nonneg.mpr he)]
  refine (oriented hp (hp.trans_le he) hk hi ?_).trans
    (mul_le_mul_of_nonneg_left (mono hu hv hu' hv')
      (mul_nonneg (abs_nonneg _) (mul_nonneg hb hc)))
  rw [uIcc_of_le he]
  intro t ht
  have ht' := hp.trans_le ht.1
  obtain ⟨h₁,h₂⟩ := ResponseChord.factor_bound hn hf hw hy ht' hl (hW t ht)
  rw [ResponseChord.blend,TrialFlow.weighted,← response_eq hf hw hy ht',abs_mul,abs_of_nonneg h₁]
  exact (mul_le_mul h₂ (response hf hw h ht' hy) (abs_nonneg _) hb).trans_eq (by
    dsimp only [coeff]
    ring)

end RationalResponse

end PeriodicFronts

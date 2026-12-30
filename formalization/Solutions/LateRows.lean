module
public import Solutions.LateCaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure averaging under the clipped estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Cubic ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}
variable {J : ℝ}

open RationalResponse
variable (h : Caps d f w a c)
include h

theorem raw (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤
      c*RationalResponse.factor (p*(B y*Sweep.reach f)) (p*(B y*Sweep.reach f))*
        (TrialFlow.trial d f w).Ni :=
  (h.test p hp y hy).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Ni_nonneg _ _ _))

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem row (hy : y ∈ levels) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ TrialFlow.project d f w * (B y*Sweep.reach f))
    (hv' : v ≤ press f w y * (B y*Sweep.reach f)) :
    |firstRow d f w y| ≤ |press f w y - TrialFlow.project d f w| *
      (c * (TrialFlow.trial d f w).Ni) * RationalResponse.factor u v := by
  have hp := project_pos (d := d) hf hw
  have hq := press_pos hf hw hy
  have hk := mul_pos (B_pos (levels_open hy)) (reach_pos hf)
  refine (oriented hp hq hk (TrialFlow.response_int hf hw hy hp hq) ?_).trans
    (mul_le_mul_of_nonneg_left (mono hu hv hu' hv')
      (mul_nonneg (abs_nonneg _) (mul_nonneg h.rate (Ni_nonneg _ _ _))))
  intro t ht
  refine (raw h (pos_interval hp hq ht) hy).trans_eq ?_
  ring

theorem clipped (hn : Near d) (hy : y ∈ levels) (hp : 0 < p) (he : p ≤ q)
    (hl : 0 < l) (hW : ∀ t ∈ Icc p q, l ≤ CutCost.widthEnd d f w t)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ p*(B y*Sweep.reach f)) (hv' : v ≤ q*(B y*Sweep.reach f)) :
    |ResponseChord.slice d f w p q y| ≤
      (q-p) * (cutWeight l y * (c * (TrialFlow.trial d f w).Ni)) * RationalResponse.factor u v := by
  have hk := mul_pos (B_pos (levels_open hy)) (reach_pos hf)
  have hb := (cutWeight_mem hl hy.2.le).1
  have hi := ResponseChord.continuous_blend hn hf hw hp he hy
  have hc := mul_nonneg h.rate (Ni_nonneg d f w)
  rw [← abs_of_nonneg (sub_nonneg.mpr he)]
  refine (oriented hp (hp.trans_le he) hk hi ?_).trans
    (mul_le_mul_of_nonneg_left (mono hu hv hu' hv')
      (mul_nonneg (abs_nonneg _) (mul_nonneg hb hc)))
  rw [uIcc_of_le he]
  intro t ht
  have ht' := hp.trans_le ht.1
  obtain ⟨h₁,h₂⟩ := ResponseChord.factor_bound hn hf hw hy ht' hl (hW t ht)
  rw [ResponseChord.blend,TrialFlow.weighted,← response_eq hf hw hy ht',abs_mul,abs_of_nonneg h₁]
  exact (mul_le_mul h₂ (raw h ht' hy) (abs_nonneg _) hb).trans_eq (by
    ring)

end LateTrace

end PeriodicFronts

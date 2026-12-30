module
public import Solutions.RationalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial cost of the first variation from a lower pressure bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
variable (h : Caps d f w a c)
include h

theorem Caps.weighted_row (hy : y ∈ levels)
    (hk : 0 < k) (hp : k ≤ TrialFlow.project d f w*reach f)
    (ht : 0 < t) (hb : budget a c t ≤ k*u) :
    B y * |firstRow d f w y| ≤
      |press f w y-TrialFlow.project d f w| * u * (TrialFlow.trial d f w).Ni := by
  have hu := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (B_pos (levels_open hy)).le (abs_nonneg (firstRow d f w y)))
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (abs_nonneg (press f w y-TrialFlow.project d f w))) (Ni_nonneg d f w)
  apply le_of_mul_le_mul_left _ hk
  linarith only [hu,hv,h.row_decay hf hw hy ht]

theorem Caps.first (hr : Regular f w) (hx : x ∈ Icc 0 (f.z sLow))
    (hk : 0 < k) (hp : k ≤ TrialFlow.project d f w*reach f)
    (ht : 0 < t) (hu : 0 ≤ u) (hb : budget a c t ≤ k*u)
    (hH : √(distance (f.z sLow)/4+7/10) ≤ H) :
    let b := TrialFlow.trial d f w
    |b.first| ≤ (distance x*u+(f.z sLow-x)*a)*H*b.Ni^2 := by
  have hz := hf.level low_band
  have hi := Ni_nonneg d f w
  have he (y) (hy : y ∈ Ico 0 (f.z sLow)) :
      |press f w y - TrialFlow.project d f w| ≤ H*(TrialFlow.trial d f w).Ni :=
    (step hf hw hr (Ico_subset_Icc_self hy)).trans (mul_le_mul_of_nonneg_right hH hi)
  let N := (TrialFlow.trial d f w).Ni
  refine (spatial (v := u*H*N^2) (u := a*H*N^2) hz hx (first_int hf hw) ?_ ?_).trans_eq ?_
  · intro y hy
    refine (h.weighted_row hf hw (TrialFlow.short hz hy) hk hp ht hb).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he _ hy) hu) hi).trans_eq ?_
    dsimp only [N]
    ring
  · intro y hy
    refine (h.row_flat hf hw (TrialFlow.short hz hy)).trans ?_
    refine (mul_le_mul_of_nonneg_right (he _ hy) (mul_nonneg h.flat hi)).trans_eq ?_
    dsimp only [N]
    ring
  dsimp only [N]
  ring

end RationalResponse

end PeriodicFronts

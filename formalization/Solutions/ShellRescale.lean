module
public import Solutions.ShellSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure and spatial rescaling for shell majorants
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem root_chord (hb : b ∈ Icc (0:ℝ) 1) (hr : ρ ≤ 4*b-2*b^2)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ 1-b*t ∧ (1-b*t)^2 ≤ 1-ρ*t/2 := by
  refine ⟨sub_nonneg.mpr (scaled hb ht).2,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hr ht.1,
    mul_nonneg (mul_nonneg (sq_nonneg b) ht.1) (sub_nonneg.mpr ht.2)]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem rescale (hp : 0 < p) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hl : 0 ≤ l) (h : l ≤ p*ρ*(2-ρ)*Sweep.reach f)
    (hb : b ∈ Icc (0:ℝ) 1) (hr : ρ ≤ 4*b-2*b^2)
    (ht : t ∈ Icc (0:ℝ) 1) (hv : 0 ≤ v) (he : v ≤ (1-b*t)*poly (l*t)) :
    p * shell f w p (ρ*t) * v^2 ≤ 1 := by
  have hu := root_chord hb hr ht
  refine shell_affine hf hw (scaled hρ ht) hp (mul_nonneg hl ht.1) ?_ hu.1 hu.2 hv he
  have hh := mul_nonneg (mul_nonneg (mul_nonneg hp.le (sq_nonneg ρ)) ht.1)
    (mul_nonneg (sub_nonneg.mpr ht.2) (Sweep.reach_pos hf).le)
  linarith only [hh,mul_le_mul_of_nonneg_right h ht.1]

end ShellBound

end PeriodicFronts

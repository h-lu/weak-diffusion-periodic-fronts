module
public import Solutions.TrialDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering the exact shifted pressure law and its two reciprocal moments
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


def clock (f : Shape) (w : ℝ → ℝ) (s : ℝ) := w s * f.j s / width
def Q (f : Shape) (w : ℝ → ℝ) (p x s : ℝ) := 1 / (velocity f w x p + disp f s)
def normSq (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  ∫ s in band, clock f w s * Q f w p x s ^ 2

theorem Q_scaled (f : Shape) (w : ℝ → ℝ) (p s : ℝ) (hx : x ∈ openLevels) :
    Q f w p x s = B x * recip f (B x) (inverse f w (B x) p) s := by
  have hb := (B_pos hx).ne'
  unfold Q velocity recip
  rw [div_add' _ _ _ hb,div_div_eq_mul_div]
  ring

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem clock_cont : ContinuousOn (clock f w) band := (hf.travel_cont hw).div_const _

theorem Q_cont (hx : x ∈ openLevels) (hp : 0 < p) : ContinuousOn (Q f w p x) band :=
  continuousOn_const.div (continuousOn_const.add (disp_cont hf)) fun _ hs =>
    (add_pos_of_pos_of_nonneg (velocity_pos hf hw hx hp) (disp_nonneg hf hs)).ne'

theorem clock_Q (hx : x ∈ openLevels) (hp : 0 < p) :
    IntegrableOn (fun s => clock f w s * Q f w p x s) band ∧
    (∫ s in band, clock f w s * Q f w p x s) = p * B x * (f.travel w/width) := by
  refine ⟨((clock_cont hf hw).mul (Q_cont hf hw hx hp)).integrableOn_compact isCompact_Icc,?_⟩
  have he := (solve hf hw (B_mem hx) hp).2
  rw [mean,avg,div_eq_iff (hf.travel_pos hw).ne',total] at he
  have h (s : ℝ) : clock f w s * Q f w p x s =
      (B x/width) * (w s * f.j s * recip f (B x) (inverse f w (B x) p) s) := by
    rw [Q_scaled _ _ _ _ hx,clock]
    ring
  simp_rw [h]
  rw [integral_const_mul,he]
  ring

theorem norm_eq (hx : x ∈ openLevels) :
    normSq f w p x =
      B x ^ 2 / width * sqMean f w (B x) (inverse f w (B x) p) * f.travel w := by
  have h (s : ℝ) : clock f w s * Q f w p x s ^ 2 =
      (B x ^ 2/width) * (w s * f.j s * recip f (B x) (inverse f w (B x) p) s ^ 2) := by
    rw [Q_scaled _ _ _ _ hx,clock]
    ring
  rw [normSq,sqMean,avg,mul_assoc,div_mul_cancel₀ _ (hf.travel_pos hw).ne',total]
  simp_rw [h]
  exact integral_const_mul _ _

theorem norm_pos (hx : x ∈ openLevels) (hp : 0 < p) : 0 < normSq f w p x := by
  rw [norm_eq hf hw hx]
  exact mul_pos (mul_pos (div_pos (sq_pos_of_pos (B_pos hx)) width_pos)
    ((sq_pos_of_pos hp).trans_le (slope_sq hf hw (B_mem hx) hp))) (hf.travel_pos hw)

theorem velocity_rate (hx : x ∈ openLevels) (hp : 0 < p) :
    HasDerivAt (velocity f w x)
      (-(B x*(f.travel w / width))/normSq f w p x) p := by
  refine (velocity_deriv hf hw hx hp).congr_deriv ?_
  rw [norm_eq hf hw hx,invRate]
  have ha := (sq_pos_of_pos hp).trans_le (slope_sq hf hw (B_mem hx) hp)
  have hb := B_pos hx
  have hc := hf.travel_pos hw
  have hd := width_pos
  field_simp

end TrialFlow

end PeriodicFronts

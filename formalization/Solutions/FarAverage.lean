module
public import Solutions.FarClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower control by unweighted integration over the actual shifts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

/-- Unnormalized expectation against the displacement clock. -/
def total (f : Shape) (w F : ℝ → ℝ) := ∫ s in band, w s * f.j s * F s

variable {F G : ℝ → ℝ} (hf : f.Valid d) (hw : Speed w)

include hf hw in
theorem total_int (hF : ContinuousOn F band) :
    IntegrableOn (fun s => w s * f.j s * F s) band :=
  ((hf.travel_cont hw).mul hF).integrableOn_compact isCompact_Icc

include hf hw in
theorem total_shift (hF : ContinuousOn F band) (a b : ℝ) :
    total f w (fun s => a*F s + b) = a*total f w F + f.travel w*b := by
  have he (s : ℝ) : w s * f.j s * (a*F s + b) =
      a*(w s*f.j s*F s) + (w s*f.j s)*b := by ring
  unfold total
  simp_rw [he]
  rw [integral_add ((total_int hf hw hF).const_mul _) ((hf.travel_integrable hw).mul_const _),
    integral_const_mul,integral_mul_const]
  rfl

include hf hw in
theorem total_le (hF : ContinuousOn F band) (hG : ContinuousOn G band)
    (he : ∀ s ∈ band, F s ≤ G s) : total f w F ≤ total f w G :=
  setIntegral_mono_on (total_int hf hw hF) (total_int hf hw hG) measurableSet_Icc
    (fun _ hs => mul_le_mul_of_nonneg_left (he _ hs)
      (mul_pos (hw.2.2.1 _ hs) (hf.j_pos hs)).le)

include hf in
theorem total_floor (hc : Cut w c) (hF : ContinuousOn F band)
    (hn : ∀ s ∈ band, 0 ≤ F s) :
    W w c * (∫ s in band, f.j s * F s) ≤ total f w F := by
  have hi : IntegrableOn (fun s => f.j s*F s) band :=
    (hf.j_cont.mul hF).integrableOn_compact isCompact_Icc
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hi.const_mul _) (total_int hf hc.speed hF) measurableSet_Icc ?_
  intro s hs
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (speed_min hc hs) (hf.j_pos hs).le) (hn s hs)

def rest (f : Shape) (s : ℝ) := f.r sHigh - f.r s

include hf

theorem rest_cont : ContinuousOn (rest f) band := continuousOn_const.sub hf.r_cont

theorem rest_integral : (∫ s in band, f.j s * rest f s) = (span f)^2 / 2 := by
  have he := band_primitive (F := fun s => -(rest f s)^2/2) (G := fun s => f.j s * rest f s)
    (((rest_cont hf).pow 2).neg.div_const 2)
    (hf.j_cont.mul (rest_cont hf)) (by
      intro s hs
      refine ((((hf.shift_rate hs).const_sub (f.r sHigh)).fun_pow 2).neg.div_const 2).congr_deriv ?_
      unfold rest
      ring)
  rw [he]
  simp only [rest,span,sub_self]
  ring

omit hf in
theorem Base.rest_lower (h : Base d w f) :
    f.travel w * (45/100 * span f) ≤ total f w (rest f) := by
  obtain ⟨c,hc⟩ := exists_cut h.speed
  have hi : 0 < W w c := lt_trans (by norm_num) hc.positive
  have hp := span_pos h.valid
  refine le_trans ?_ (total_floor h.valid hc (rest_cont h.valid)
    (fun _ hs => sub_nonneg.mpr (h.valid.r_strict.monotoneOn hs high_band hs.2)))
  rw [rest_integral h.valid]
  linarith only [mul_le_mul_of_nonneg_right (h.duration_bound hc) hp.le,
    mul_pos hi (sq_pos_of_pos hp)]

end Radial

end PeriodicFronts

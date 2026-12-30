module
public import Solutions.LimitFrames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two-point inequality for coincident observation clocks
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

def threshold (M c : ℝ) := 4*((c+1)*M^2)^3

theorem threshold_pos (hM : 0 < M) (hc : 0 < c) : 0 < threshold M c := by
  unfold threshold
  positivity

namespace Peak
variable (hm : Peak δ f g x) (hf : Frame d k M c f) (hg : Frame d k M c g)
  (hw : Speed w) (hj : EqOn f.j g.j band) (hδ : 0 < δ)
include hm hf hg hw hj hδ

theorem mean_lower : -(c*δ) ≤ g.mean w x - f.mean w x := by
  apply pressure_order hf.valid hg.valid hw hj hm.1
  intro s hs
  have hu := hf.slope s hs x hm.1
  have hv := hg.slope s hs x hm.1
  have hl := mul_le_mul hu.1 hv.1 hf.pos.le (hf.pos.le.trans hu.1)
  have he := hm.weak hf.valid hg.valid hs hδ (hf.cut s hs)
  linarith only [he,mul_le_mul_of_nonneg_left hl (mul_pos hf.coeff hδ).le]

theorem mean_strict (ht : threshold M c * δ ≤ below δ f g x + (f.r sLow - g.r sLow)) :
    (c+1)*δ ≤ g.mean w x - f.mean w x := by
  apply pressure_order hf.valid hg.valid hw hj hm.1
  intro s hs
  have hu := hf.slope s hs x hm.1
  have hv := hg.slope s hs x hm.1
  have hh := mul_le_mul hu.2 hv.2 (hf.pos.le.trans hv.1) hf.upper.le
  have hp : 0 < c+1 := by linarith only [hf.coeff]
  have hh' : (4*((c+1)*M^2)^3)*δ ≤ below δ f g x + (f.r s-g.r s) := by
    rw [clock_shift hf.valid hg.valid hj hs]
    exact ht
  have he := hm.strong hf.valid hg.valid hδ (mul_pos hp (sq_pos_of_pos hf.upper)) hh'
  linarith only [he,mul_le_mul_of_nonneg_left hh (mul_pos hp hδ).le]

end Peak

/-- A positive two-point maximum from the past cannot exceed a fixed
multiple of the spatial penalty when the observation clocks agree. -/
theorem common_contact (hf : Frame d k M c f) (hg : Frame d k M c g)
    (hw : Speed w) (hj : EqOn f.j g.j band) (hδ : 0 < δ)
    (hx : Peak δ f g x) (hy : Peak δ g f y)
    (hr : 0 ≤ 2*(f.mean w x-g.mean w x)+2*(g.mean w y-f.mean w y)+δ) :
    below δ f g x + below δ g f y < 2*threshold M c * δ := by
  have he : below δ f g x + (f.r sLow - g.r sLow) < threshold M c * δ := by
    by_contra! ht
    linarith only [hx.mean_strict hf hg hw hj hδ ht,
      hy.mean_lower hg hf hw hj.symm hδ,hr,hδ]
  have hh : below δ g f y + (g.r sLow - f.r sLow) < threshold M c * δ := by
    by_contra! ht
    linarith only [hy.mean_strict hg hf hw hj.symm hδ ht,
      hx.mean_lower hf hg hw hj hδ,hr,hδ]
  linarith only [he,hh]

end Entire

end PeriodicFronts

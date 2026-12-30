module
public import Solutions.LimitPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity and the time modulus from averaging
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

def height (G : ℝ → Shape) (p : ℝ × ℝ) : ℝ := (G p.1).M p.2

namespace Bounds
variable (h : Bounds d k M G) (hw : Speed w)
include h hw

theorem mean_upper (t : ℝ) (hx : x ∈ levels) : (G t).mean w x ≤ 1/k := by
  have hv := h.valid t
  apply le_of_mul_le_mul_left _ (hv.travel_pos hw)
  rw [hv.mean_mul hw,Shape.travel,← integral_mul_const]
  refine setIntegral_mono_on (hv.mean_integrable hw hx)
    ((hv.travel_integrable hw).mul_const _) measurableSet_Icc ?_
  intro s hs
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le h.pos (h.slope t s hs x hx).1)
    (mul_pos (hw.2.2.1 _ hs) (hv.j_pos hs)).le

variable (ha : Averaged w G)
include ha

theorem time_lip (hx : x ∈ levels) (s t : ℝ) :
    dist ((G t).M x) ((G s).M x) ≤ 2*(1/k) * dist t s := by
  rw [Real.dist_eq,Real.dist_eq]
  apply slope_bound (fun z => ((ha z).2.2 x hx).2) _ s t
  intro z
  rw [abs_le]
  have hv := h.valid z
  constructor
  · linarith only [h.mean_upper hw z zero_level,hv.mean_pos hw hx]
  linarith only [h.mean_upper hw z hx,hv.mean_pos hw zero_level]

theorem continuous : ContinuousOn (height G) (univ ×ˢ levels) := by
  rintro ⟨t,x⟩ ⟨_,hx⟩
  have he := ((h.valid t).2.1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (levels_open hx)))
  have ht := ((tendsto_iff_dist_tendsto_zero.mp
    (continuous_fst.tendsto (t,x))).const_mul (2*(1/k))).add
      (tendsto_iff_dist_tendsto_zero.mp (he.tendsto.comp (continuous_snd.tendsto (t,x))))
  rw [mul_zero,zero_add] at ht
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (dist_triangle _ ((G t).M p.2) _).trans
    (add_le_add (h.time_lip hw ha hp.2 t p.1) le_rfl)

end Bounds

end Entire

end PeriodicFronts

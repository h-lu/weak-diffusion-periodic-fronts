module
public import Solutions.PowerHardyOneSided
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A width barrier on the lower pressure side only
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {e : ℝ}

def OneCover (d : ℝ) (f : Shape) (w : ℝ → ℝ) (e p τ T : ℝ) : Prop :=
  ∀ x ∈ Ico (f.z sLow) 1, 0 < drop f w e p x →
    CutCost.outerWidth d f w x ≤ T*(1-τ*drop f w e p x)

theorem drop_pos (hp : e < p) (hx : 0 < drop f w e p x) : press f w x < p :=
  sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hp)).mp hx)

theorem drop_mul (hp : e < p) (x : ℝ) :
    (p-e) * drop f w e p x = p-press f w x :=
  mul_div_cancel₀ _ (sub_pos.mpr hp).ne'

theorem linear (hx : x ∈ Icc (0:ℝ) 1) (h₀ : p*δ+r/2 ≤ a*T)
    (h₁ : e*δ+r/2 ≤ a*T*(1-τ)) :
    (p-(p-e)*x)*δ+r/2 ≤ a*(T*(1-τ*x)) := by
  linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_right h₁ hx.1]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem barrier (hx : x ∈ Ico (f.z sLow) 1) (hp : press f w x < p)
    (hu : 0 < u) (hv : p*JointMass.tariff f - 1/4 ≤ v)
    (h : capLength d ≤ u ∨ p*gap d+(1-f.z sLow)/2 ≤ (1-v*u)*u) :
    CutCost.outerWidth d f w x ≤ u := by
  have hm := CutCost.width_mem hn hf hw hx
  by_contra! hlt
  have ht := h.resolve_left (not_le.mpr (hlt.trans_le hm.2.2))
  have hh := press_pos hf hw (outer_mem hf hx)
  have hl := UpperPrice.mass_width_floor hn hf hw (hh.trans hp)
    (show u ∈ Ioc 0 (capLength d) from ⟨hu,hlt.le.trans hm.2.2⟩)
  have hg := MassDistance.mass_order hf hw hh hp.le
    (show u ∈ Icc (0:ℝ) 1 from ⟨hu.le,hlt.le.trans (hm.2.2.trans (cap_spec hn).1.2.le)⟩)
    ⟨hm.1.le,hm.2.2.trans (cap_spec hn).1.2.le⟩ hlt.le
  linarith only [ht,mul_le_mul_of_nonneg_right hv (sq_nonneg u),hl,hg,
    UpperPrice.outer_price hn hf hw hx,hx.1,mul_lt_mul_of_pos_right hp hn.1]

theorem width_linear (hx : x ∈ Ico (f.z sLow) 1)
    (hu : CutCost.outerWidth d f w x ≤ u)
    (hv : 0 ≤ v) (hk : press f w x*JointMass.tariff f-1/4 ≤ v) :
    (1-v*u)*CutCost.outerWidth d f w x ≤ press f w x*gap d+(1-f.z sLow)/2 := by
  have hm := CutCost.width_mem hn hf hw hx
  linarith only [UpperPrice.outer_quadratic hn hf hw hx,hx.1,
    mul_le_mul_of_nonneg_right hk (sq_nonneg (CutCost.outerWidth d f w x)),
    mul_le_mul_of_nonneg_right hu (mul_nonneg hv hm.1.le)]

end PowerHardy

end PeriodicFronts

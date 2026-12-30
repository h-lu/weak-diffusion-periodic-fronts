module
public import Solutions.TwinIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Global turn increments and the primitive recovered from the normalized potential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

theorem size_le {b : ℝ} (hb : b ∈ levels) (hx : x ∈ Icc 0 b) :
    Green.size x ≤ Green.size b :=
  Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hb.2) (sub_le_sub_left hx.2 1) (by norm_num)

theorem sub_levels (hb : b ∈ levels) : Icc 0 b ⊆ levels :=
  fun _ hx => ⟨hx.1,hx.2.trans_lt hb.2⟩

theorem size_zero : Green.size 0 = 1 := by simp [Green.size,Green.power]

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem height_smooth (t : ℝ) : Mix.Smooth (H.height t) :=
  shapePotential_smooth (h₀.mode_smooth t)

theorem height_flux (t : ℝ) (hx : x ∈ openLevels) :
    Green.flux (H.height t) x = -2*H.first t x := by
  have he := Mix.dx_potential (h₀.mode_smooth t) hx
  unfold Green.flux height first
  unfold Mix.dx at he
  linarith only [he]

theorem dual (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ levels) :
    Green.dual (H.height t) x = H.mode t x := by
  have hd := ((level_primitive_deriv (h₀.mode_smooth t).continuousOn
    (levels_open hx)).const_mul (-2:ℝ))
  have hu : HasDerivAt (Green.flux (H.height t)) (-2*H.mode t x) x := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (levels_open hx)] with y hy
    exact h₀.height_flux _ hy
  linarith only [hu.unique ((h₀.green ha t).regular.flux_deriv hx)]

theorem weighted_deriv (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ levels) :
    HasDerivAt (Green.weighted (H.height t)) (-2*H.first t x) x :=
  ((h₀.green ha t).regular.weighted hx).congr_deriv (h₀.height_flux t (levels_open hx))

theorem integral_cont (ha : 0 < H.amp) (hl : l ≤ r) : ContinuousOn (H.integral l r) levels := by
  have hu := h₀.green ha r
  have hv := h₀.green ha l
  refine (((hu.regular.cont.sub hv.regular.cont).div_const ε).add
    (continuousOn_const (c := H.integral l r 0))).congr ?_
  intro x hx
  change H.integral l r x = (H.height r x-H.height l x)/ε+H.integral l r 0
  rw [h₀.height_change ha hl hx,mul_div_cancel_left₀ _ h₀.visc.ne',sub_add_cancel]

theorem integral_bound (ha : 0 < H.amp) (hl : l ≤ r) (hx : x ∈ levels) :
    |H.integral l r x| ≤ pushC k K*Green.size x*(r-l) :=
  segment_bound hl (fun t _ => h₀.push_bound ha t hx)

theorem increment (ha : 0 < H.amp) (hl : l ≤ r) (hx : x ∈ levels) :
    |H.height r x-H.height l x| ≤ ε*(2*pushC k K*Green.size x*(r-l)) := by
  have hb := h₀.integral_bound ha hl zero_level
  rw [size_zero,mul_one] at hb
  have hd := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (pushC_pos h₀.pos h₀.big).le (Green.size_one hx)) (sub_nonneg.mpr hl)
  rw [h₀.height_change ha hl hx,abs_mul,abs_of_pos h₀.visc]
  apply mul_le_mul_of_nonneg_left _ h₀.visc.le
  linarith only [abs_sub (H.integral l r x) (H.integral l r 0),
    h₀.integral_bound ha hl hx,hb.trans hd]

end Good

end Coupling

end Twin

end PeriodicFronts

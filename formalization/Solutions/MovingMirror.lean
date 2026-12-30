module
public import Solutions.MovingPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The canonical even pressure of an arbitrary realized limit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

/-- Only positive levels and zero enter the definition of a valid shape.
Use this representative when differentiating at the centre. -/
def mirror (f : Shape) (w : ℝ → ℝ) (x : ℝ) := f.mean w |x|

theorem mirror_eq (f : Shape) (w : ℝ → ℝ) (hx : x ∈ levels) :
    mirror f w x = f.mean w x := by
  rw [mirror,abs_of_nonneg hx.1]

theorem mirror_same (he : SameShape f g) (w : ℝ → ℝ) (hr : RegularSlope f.u) :
    EqOn (f.mean w) (mirror g w) openLevels := by
  intro x hx
  rw [mirror,← he.mean w ⟨abs_nonneg _,abs_lt.mpr hx⟩]
  simp only [Shape.mean,Shape.P,B,sq_abs,slope_abs hr hx]

theorem second_same (he : SameShape f g) (w : ℝ → ℝ) (hx : x ∈ levels) :
    f.second w x = g.second w x := by
  rw [Shape.second,Shape.second,he.duration w]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [he.jac hs,he.press hx hs]

theorem linear_same {H V : ℝ → ℝ} (hf : f.Valid d) (he : SameShape f g)
    (hv : EqOn H V openLevels) (w : ℝ → ℝ) (hx : x ∈ levels) :
    linear f w H x = linear g w V x := by
  have hi := levels_open hx
  have h₁ := hv.deriv isOpen_Ioo
  have h₂ := h₁.deriv isOpen_Ioo
  have hd : L₀ H x = L₀ V x := by rw [L₀,L₀,h₁ hi,h₂ hi]
  have ha : EqOn (fun s => (f.P s x - f.mean w x) * (H (f.z s) - H x))
      (fun s => (g.P s x - g.mean w x) * (V (g.z s) - V x)) band := by
    intro s hs
    dsimp only
    rw [he.press hx hs,he.mean w hx,hv hi,hv (levels_open (hf.level hs)),he.2.2.2 hs]
  rw [linear,linear,hd,second_same he w hx,he.duration]
  exact congrArg (fun b => g.second w x * L₀ V x + 2/g.travel w*b) (form_congr w ha)

variable (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w)
include ho hl hw

theorem mirror_smooth (t : ℝ) : ContDiffOn ℝ ∞ (mirror (G t) w) openLevels := by
  obtain ⟨_,_,_,_,_,h,he⟩ := ho.extract hl
  exact (mean_smooth hw (h.valid t) (h.readout t).regular).congr
    fun _ hx => (mirror_same (he t) w (h.readout t).regular hx).symm

theorem mirror_neumann (t : ℝ) : deriv (mirror (G t) w) 0 = 0 := by
  obtain ⟨_,_,_,_,_,h,he⟩ := ho.extract hl
  rw [← (mirror_same (he t) w (h.readout t).regular).deriv isOpen_Ioo (levels_open zero_level)]
  exact neumann hw (h.valid t) (h.readout t).regular

theorem realized_pressure (hx : x ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => (G u).mean w x)
      (linear (G t) w (mirror (G t) w) x) t := by
  obtain ⟨_,_,_,_,_,h,he⟩ := ho.extract hl
  rw [← linear_same (h.valid t) (he t) (mirror_same (he t) w (h.readout t).regular) w hx]
  exact (pressure_time h hl hw hx t).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (he u).symm.mean w hx)

theorem realized_clock (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => (G u).j s)
      (2 * (G t).z s * (G t).P s ((G t).z s) * deriv (mirror (G t) w) ((G t).z s)) t := by
  obtain ⟨_,_,_,_,_,h,he⟩ := ho.extract hl
  have hz := (h.valid t).level hs
  rw [← (he t).2.2.2 hs,← (he t).press hz hs,
    ← (mirror_same (he t) w (h.readout t).regular).deriv isOpen_Ioo (levels_open hz)]
  exact (clock_time h hl hw hs t).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (he u).symm.jac hs)

end Moving

end PeriodicFronts

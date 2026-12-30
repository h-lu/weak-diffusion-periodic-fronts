module
public import Solutions.ShiftOptimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Derivative of the exterior optimum on the actual pressure curve
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def gapValue (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :=
  p*optValue d f w p 1 - p*optValue d f w p y

def pathValue (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  gapValue d f w y (press f w y)

def termDiff (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  term d f w (press f w y) 1 - term d f w (press f w y) y

def corrDiff (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  correction d f w (press f w y) 1 - correction d f w (press f w y) y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem gap_space (hp : 0 < p) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => gapValue d f w x p) (-(p*integrand d f w y p)) y :=
  ((opt_space hn hf hw hp hy).const_mul p).const_sub _

theorem path_cont : ContinuousOn (pathValue d f w) levels :=
  let hc := press_cont hf hw
  have hm : MapsTo (press f w) levels (Ioi 0) := fun _ hy => press_pos hf hw hy
  (hc.mul ((opt_one_cont hn hf hw).comp hc hm)).sub
    (hc.mul (opt_joint hn hf hw continuousOn_id hc (fun _ hy => hy)
      (fun _ hy => press_pos hf hw hy)))

theorem path_deriv (hr : Regular f w) (hy : y ∈ Ico (f.z sLow) 1) :
    HasDerivAt (pathValue d f w)
      (-((termDiff d f w y + corrDiff d f w y)*deriv (press f w) y)) y := by
  have hi := outer_pos hn hf hy
  have hx := outer_mem hf hy
  have hp := press_pos hf hw hx
  have hc : ContinuousOn (fun t : ℝ × ℝ => -(t.2 * integrand d f w t.1 t.2))
      (Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) :=
    (continuous_snd.continuousOn.mul (integrand_cont (S := Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) hn hf hw
      continuous_fst.continuousOn continuous_snd.continuousOn
      (fun _ ht => Ioo_subset_Ico_self ht.1) (fun _ ht => ht.2))).neg
  have h₁ := moving_quotient (F := gapValue d f w) (D := fun x p => -(p*integrand d f w x p))
    (Ioo_mem_nhds hi.1 hi.2) ordConnected_Ioo
    (fun _ hu _ hv => gap_space hn hf hw hv hu) hc
    ((press_cont hf hw).mono Ioo_subset_Ico_self)
    (fun _ hu => press_pos hf hw (Ioo_subset_Ico_self hu))
  have h₂ := ((opt_deriv hn hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le)).sub
    (opt_deriv hn hf hw hp (Ico_subset_Icc_self hy))).comp y (hr.pressure_at hi)
  have h₃ : HasDerivAt (pathValue d f w)
      (-(press f w y*integrand d f w y (press f w y)) +
       (-price d f w (press f w y) 1 - -price d f w (press f w y) y)*deriv (press f w) y) y := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine (h₁.add (hasDerivAt_iff_tendsto_slope.mp h₂)).congr'
      (Eventually.of_forall fun u => ?_)
    rw [slope_def_field,slope_def_field,← add_div]
    change (gapValue d f w u (press f w u) - gapValue d f w y (press f w u) +
      (gapValue d f w y (press f w u) - gapValue d f w y (press f w y))) / _ = _
    rw [sub_add_sub_cancel]
    rfl
  refine h₃.congr_deriv ?_
  rw [integrand,recover_low hf hw hx,sub_self,mul_zero,mul_zero,price,price,termDiff,corrDiff]
  ring

end ShiftMode

end PeriodicFronts

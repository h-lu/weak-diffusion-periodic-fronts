module
public import Solutions.EdgePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The comparison primitive and its derivative on the open interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EdgeGain
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem transport_deriv (hn : Near d) (hx : x < 1) :
    HasDerivAt (transport d) (-3/2 * amplitude d x) x := by
  have hc := (cap_spec hn).1.1
  have hu := amplitude_pos hn hx
  have h := (hasDerivAt_id' x).const_sub 1
  refine (h.fun_mul ((h.div_const (capLength d)).sqrt
    (div_pos (sub_pos.mpr hx) hc).ne')).congr_deriv ?_
  change -1 * amplitude d x + (1-x) * (-1 / capLength d / (2 * amplitude d x)) = _
  field_simp
  linarith only [amplitude_sq hn hx]

theorem potential_deriv (hn : Near d) (hr : Regular f w) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (potential d f w) (current d f w x) x := by
  have h : HasDerivAt (dev f w) (deriv (press f w) x) x :=
    (hr.pressure_at hx).sub_const (press f w (f.z sLow))
  refine (((transport_deriv hn hx.2).fun_mul (h.pow 2)).div_const 2).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,current]
  ring

theorem potential_left (d : ℝ) (hf : f.Valid d) (hw : Speed w) :
    Tendsto (potential d f w) (𝓝[>] f.z sLow) (𝓝 0) := by
  have hz := hf.level low_band
  have hc : ContinuousOn (potential d f w) levels :=
    (((transport_cont d).continuousOn.mul (((press_cont hf hw).sub
      continuousOn_const).pow 2)).div_const 2)
  have h := (hc _ hz).tendsto.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT hz.2) (fun _ hx => ⟨hz.1.trans hx.1.le,hx.2⟩)))
  simpa only [potential,dev,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] using h

end EdgeGain

end PeriodicFronts

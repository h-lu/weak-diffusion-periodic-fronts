module
public import Solutions.CenterFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Representing a pressure offset by the integral of the surviving weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem mass_parts (hr : Regular f w) (hz : z ∈ levels) :
    (∫ x in Ico z 1, flux d f w x) =
      ∫ x in Ico z 1, weight d f w x * (press f w x - press f w z) := by
  have hs : Ico z 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hi := (flux_int hn hf hw hr).mono_set hs
  have hj := (weighted_int hn hf hw (press f w z)).mono_set hs
  have hd (x : ℝ) (hx : x ∈ Ioo z 1) :
      HasDerivAt (fun y => survival d f w y * (press f w y - press f w z))
        (flux d f w x - weight d f w x * (press f w x - press f w z)) x := by
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hz.1.trans_lt hx.1,hx.2⟩
    refine ((survival_deriv hn hf hw hx').fun_mul
      ((hr.pressure_at hx').sub_const (press f w z))).congr_deriv ?_
    rw [flux,mirror_grad _ _ hx']
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz.2 hd
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hz.2.le).mpr (hi.sub hj))
    (survival_left hn hf hw hz) (survival_right hn hf hw hz)
  rw [intervalIntegral.integral_of_le hz.2.le,← integral_Ico_eq_integral_Ioc,
    integral_sub hi hj,sub_self,sub_eq_zero] at he
  exact he

theorem center_gradient (hr : Regular f w) :
    (∫ x in levels, flux d f w x) = center d f w - press f w 0 :=
  (mass_parts hn hf hw hr zero_level).trans (barycenter hn hf hw _)

theorem center_exterior (hr : Regular f w) :
    center d f w - press f w (f.z sLow) =
      (∫ x in Ico 0 (f.z sLow), weight d f w x * dev f w x) +
        ∫ x in Ico (f.z sLow) 1, survival d f w x * deriv (press f w) x := by
  have hz := hf.level low_band
  rw [← barycenter hn hf hw,split_levels hz (weighted_int hn hf hw _),
    ← mass_parts hn hf hw hr hz]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico (fun x hx => ?_)
  rw [flux,mirror_grad _ _ (outer_pos hn hf hx)]

end CenterLaw

end PeriodicFronts

module
public import Solutions.RadialEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A continuous radial average and the derivative at its centre
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

variable {W : Window} {A : Sample d} {G : ℝ → Shape} {H : ℕ → ST} {U : ST} {τ δ : ℝ}

theorem scale_inside (hy : y ∈ openLevels) (hx : x ∈ Icc (0:ℝ) 1) : y*x ∈ openLevels :=
  level_scale hy (by rwa [uIcc_of_le zero_le_one])

theorem slope_zero (hr : RegularSlope f.u) : deriv f.u 0 = 0 := by
  have he := slope_diff hr (levels_open zero_level)
  have hd : HasDerivAt f.u (deriv f.u 0 * -1) 0 := by
    have he' : HasDerivAt f.u (deriv f.u 0) (-(0:ℝ)) := by simpa using he
    refine (he'.comp 0 (hasDerivAt_id' (0:ℝ)).fun_neg).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (levels_open zero_level)] with x hx
    exact (hr.even x hx).symm
  linarith [he.unique hd]

theorem radial_center (hr : RegularSlope f.u) : HasDerivAt (radial f) 0 0 := by
  let F := fun x v => f.u (x*v)
  let D := fun x v => deriv f.u (x*v)*v
  have hc (x : ℝ) (hx : x ∈ openLevels) : ContinuousOn (F x) (Icc 0 1) :=
    hr.smooth.continuousOn.comp (continuous_const.mul continuous_id').continuousOn
      (fun _ hv => scale_inside hx hv)
  have hd : ContinuousOn (Function.uncurry D) (openLevels ×ˢ Icc (0:ℝ) 1) := by
    have hv : ContinuousOn (fun p : ℝ × ℝ => deriv f.u (p.1*p.2)) (openLevels ×ˢ Icc 0 1) :=
      (slope_deriv_cont hr).comp (continuous_fst.mul continuous_snd).continuousOn
        (fun _ hp => scale_inside hp.1 hp.2)
    exact hv.mul continuous_snd.continuousOn
  have he (x : ℝ) (hx : x ∈ openLevels) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z => F z v) (D x v) x := by
    refine ((slope_diff hr (scale_inside hx hv)).comp x
      ((hasDerivAt_id' x).mul_const v)).congr_deriv ?_
    simp [D]
  refine (average_deriv isOpen_Ioo isCompact_Icc (levels_open zero_level) hc hd he).congr_deriv ?_
  simp [D,slope_zero hr]

theorem radial_cont {G : ℝ → Shape}
    (hc : ContinuousOn (fun p : ℝ × ℝ => (G p.1).u p.2) (plane openLevels)) :
    ContinuousOn (fun p : ℝ × ℝ => radial (G p.1) p.2) (plane openLevels) := by
  refine average_cont (F := fun p : ℝ × ℝ => fun v => (G p.1).u (p.2*v))
    (isOpen_univ.prod isOpen_Ioo) isCompact_Icc ?_
  exact hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd)).continuousOn
    (fun _ hp => ⟨mem_univ _,scale_inside hp.1.2 hp.2⟩)

theorem constant_cont (hr : RegularSlope f.u) :
    ContinuousOn (radial f) openLevels :=
  section_cont (F := fun _ : ℝ => radial f)
    (radial_cont (G := fun _ => f)
      (hr.smooth.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
    (mem_univ 0)

end Radial

end PeriodicFronts

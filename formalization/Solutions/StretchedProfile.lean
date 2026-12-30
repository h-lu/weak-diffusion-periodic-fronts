module
public import Solutions.StretchedEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint smoothness and the exact stretched flux of the physical front
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FullProfile

theorem slope_joint (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (Function.uncurry (Plan.slope (quantile d n))) (t,y) := by
  have hd := ((h.quantile_smoothAt t hy).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds hy)] with z hz
  exact (deriv_space_component (f := Function.uncurry (quantile d n))
    ((h.quantile_smoothAt z.1 hz.2).differentiableAt (by simp))).deriv

theorem pressure_joint (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (Function.uncurry (inverseSlope (quantile d n))) (t,y) :=
  contDiffAt_const.div (h.slope_joint t hy) (h.slope_pos t hy).ne'

theorem shift_smooth (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) : ContDiff ℝ ∞ (shift (quantile d n)) := by
  have hp : ContDiff ℝ ∞ (fun t => inverseSlope (quantile d n) t 0) :=
    contDiff_iff_contDiffAt.mpr fun t => (h.pressure_joint t (levels_open zero_level)).comp t
      (g := Function.uncurry (inverseSlope (quantile d n))) (f := fun s : ℝ => (s,0))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd (t : ℝ) : HasDerivAt (shift (quantile d n))
      (F (electric Y t)+2*ε*inverseSlope (quantile d n) t 0) t := by
    rw [h.shift_eq]
    exact h.centre_rate hc hε hη t
  have hs : ContDiff ℝ ∞ (deriv (shift (quantile d n))) := by
    rw [show deriv (shift (quantile d n)) = _ from funext (fun t => (hd t).deriv)]
    exact (contDiff_const.mul (hc.electric_smooth hε hη)).add (contDiff_const.mul hp)
  apply contDiff_infty.mpr
  intro m
  apply ContDiff.of_le (n := ((m+1:ℕ) : ℕ∞ω)) _ (by simp)
  rw [Nat.cast_succ,contDiff_succ_iff_deriv]
  exact ⟨fun x => (hd x).differentiableAt,by simp,hs.of_le (by simp)⟩

theorem rescaled_smooth (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) :
    ContDiff ℝ ∞ (Function.uncurry (rescaled ε (quantile d n))) := by
  have ht : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1/ε) := contDiff_fst.div_const ε
  have hv : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Plan.slope (quantile d n) (z.1/ε) (tanh z.2)) :=
    contDiff_iff_contDiffAt.mpr fun z => (h.slope_joint (z.1/ε) (stretch_mem z.2)).comp z
      (g := Function.uncurry (Plan.slope (quantile d n)))
      (f := fun s : ℝ × ℝ => (s.1/ε,tanh s.2))
      (ht.prodMk (stretch_smooth.comp contDiff_snd)).contDiffAt
  exact (stretchWeight_smooth.comp contDiff_snd).mul
    (hv.sub ((h.shift_smooth hc hε hη).comp ht))

theorem rescaled_value (_h : FullProfile ε Y n) (t x : ℝ) :
    rescaled ε (quantile d n) t x + stretchWeight x*shift (quantile d n) (t/ε) =
      B (tanh x)*Plan.slope (quantile d n) (t/ε) (tanh x) := by
  unfold rescaled centered stretchWeight
  ring


theorem rescaled_flux (h : FullProfile ε Y n) (t : ℝ) :
    stretchFlux (rescaled ε (quantile d n) t) (shift (quantile d n) (t/ε)) =
      fun x => -deriv (inverseSlope (quantile d n) (t/ε)) (tanh x) := by
  ext x
  have hy := stretch_mem x
  have hb := B_pos hy
  have hv := h.slope_pos (t/ε) hy
  have hd := ((h.slope_smooth (t/ε) hy).differentiableAt (by simp)).hasDerivAt
  have hs := hd.comp x (stretch_deriv x)
  have hu := ((stretchWeight_deriv x).fun_mul
    (hs.sub_const (shift (quantile d n) (t/ε)))).deriv
  have hp := ((hasDerivAt_const (tanh x) (1:ℝ)).fun_div hd hv.ne').deriv
  change deriv (rescaled ε (quantile d n) t) x = _ at hu
  change deriv (inverseSlope (quantile d n) (t/ε)) (tanh x) = _ at hp
  simp only [stretchFlux,h.rescaled_value,hu,hp]
  simp only [rescaled,centered,stretchWeight,Function.comp_apply]
  field_simp
  ring

theorem rescaled_time (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t x : ℝ) :
    HasDerivAt (fun a => rescaled ε (quantile d n) a x)
      (stretchRate (rescaled ε (quantile d n) t) (shift (quantile d n) (t/ε))
        (inverseSlope (quantile d n) (t/ε) 0) x) t := by
  have hy := stretch_mem x
  have hs : HasDerivAt (shift (quantile d n)) (F (electric Y (t/ε)) +
      2*ε*inverseSlope (quantile d n) (t/ε) 0) (t/ε) := by
    rw [h.shift_eq]
    exact h.centre_rate hc hε hη (t/ε)
  have hh := ((h.slope_time (t/ε) hy).fun_sub hs).comp t ((hasDerivAt_id' t).div_const ε)
  have hp := (((smooth_derivAt (h.pressure_smooth (t/ε) hy)).differentiableAt
    (by simp)).hasDerivAt.comp x (stretch_deriv x)).neg.deriv
  refine (hh.const_mul (B (tanh x))).congr_deriv ?_
  rw [stretchRate,h.rescaled_flux]
  change deriv (fun y => -deriv (inverseSlope (quantile d n) (t/ε)) (tanh y)) x = _ at hp
  rw [hp,stretchWeight]
  field_simp
  ring

end FullProfile
end PeriodicFronts

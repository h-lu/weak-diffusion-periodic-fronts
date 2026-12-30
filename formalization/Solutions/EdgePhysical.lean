module
public import Solutions.EdgePosition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-period pressure identity and the time law in the original physical clock
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {T c : ℝ}

def edgePosition (d : ℝ) (n : ST) : ST := fun t x => quantile d n t (tanh x)
def edgeSlope (d : ℝ) (n : ST) : ST := fun t x =>
  B (tanh x) * Plan.slope (quantile d n) t (tanh x)
def edgePressure (d : ℝ) (n : ST) : ST := fun t x => (edgeSlope d n t x)⁻¹
def edgeFlux (d : ℝ) (n : ST) (c : ℝ) : ST := fun t x =>
  deriv (edgePressure d n t) x - 2*tanh x*(edgePressure d n t x-c)
def edgeDrift (ε : ℝ) (Y : ℝ → X d) (c t : ℝ) := F (electric Y t) + 2*ε*c

theorem edgeDrift_cont (h : ClassicalOn ε η univ Y) (c : ℝ) :
    Continuous (edgeDrift ε Y c) :=
  (continuous_const.mul h.field_cont).add continuous_const

theorem edgeRate_identity (hε : 0 < ε) (ht : 0 < T) (Y : ℝ → X d) :
    (∫ t in (0:ℝ)..T, F (electric Y t)) + 2*ε*(T*edgeRate ε Y T) = 0 := by
  rw [edgeRate,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_neg]
  field_simp
  ring

theorem edgeDrift_stop (hc : ClassicalOn ε η univ Y) (hε : 0 < ε) (ht : 0 < T) :
    anchored (edgeDrift ε Y (edgeRate ε Y T)) T = 0 := by
  have hh : Continuous (fun t => F (electric Y t)) := continuous_const.mul hc.field_cont
  unfold anchored edgeDrift
  rw [intervalIntegral.integral_add (hh.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  linarith only [edgeRate_identity hε ht Y]

theorem Edge.spaceSlice {f : ST} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) :=
  hf.comp (f := fun x : ℝ => (t,x)) (contDiff_const.prodMk contDiff_id)

namespace FullProfile
variable (hn : FullProfile ε Y n)
include hn

theorem edge_smooth : ContDiff ℝ ∞ (Function.uncurry (edgePosition d n)) :=
  contDiff_iff_contDiffAt.mpr fun z => (hn.quantile_smoothAt z.1 (stretch_mem z.2)).comp z
    (g := Function.uncurry (quantile d n)) (f := fun a : ℝ × ℝ => (a.1,tanh a.2))
    (contDiff_fst.prodMk (stretch_smooth.comp contDiff_snd)).contDiffAt

theorem edge_periodic (hp : Function.Periodic Y T) :
    Function.Periodic (edgePosition d n) T := by
  intro t
  ext x
  unfold edgePosition
  rw [← hn.stateQ_eq,← hn.stateQ_eq,hp t]

theorem edge_space (t x : ℝ) :
    HasDerivAt (edgePosition d n t) (edgeSlope d n t x) x := by
  have hd := ((hn.quantile_space t (stretch_mem x)).differentiableAt (by simp)).hasDerivAt
  exact (hd.comp x (stretch_deriv x)).congr_deriv (mul_comm _ _)

theorem edge_slope_pos (t x : ℝ) : 0 < edgeSlope d n t x :=
  mul_pos (B_pos (stretch_mem x)) (hn.slope_pos t (stretch_mem x))

theorem edge_pressure_smooth : ContDiff ℝ ∞ (Function.uncurry (edgePressure d n)) := by
  have he : SpaceJet.dx 1 (edgePosition d n) = edgeSlope d n := by
    ext t x
    rw [SpaceJet.dx_one,(hn.edge_space t x).deriv]
  have hs := SpaceJet.smooth_partial hn.edge_smooth
  rw [he] at hs
  exact hs.inv fun z => (hn.edge_slope_pos z.1 z.2).ne'

theorem edge_pressure_eq (t x : ℝ) :
    stretchWeight x * edgePressure d n t x = inverseSlope (quantile d n) t (tanh x) := by
  have hb := B_pos (stretch_mem x)
  have hs := hn.slope_pos t (stretch_mem x)
  rw [stretchWeight,edgePressure,edgeSlope,inverseSlope]
  field_simp

theorem edge_density (t x : ℝ) :
    deriv (n t) (d+edgePosition d n t x) = stretchWeight x * (edgePressure d n t x / 2) := by
  rw [← mul_div_assoc,hn.edge_pressure_eq,hn.pressure_eq _ (stretch_mem x),edgePosition]
  ring

theorem edge_time (c t x : ℝ) :
    HasDerivAt (fun s => edgePosition d n s x)
      (tanh x * edgeDrift ε Y c t - ε * edgeFlux d n c t x) t := by
  have hc : ContDiff ℝ ∞ (edgePressure d n t) :=
    Edge.spaceSlice hn.edge_pressure_smooth t
  have hd := ((stretchWeight_deriv x).fun_mul
    ((hc.differentiable (by simp) x).hasDerivAt))
  have hf := ((hn.pressure_smooth t (stretch_mem x)).differentiableAt
    (by simp)).hasDerivAt.comp x (stretch_deriv x)
  have he := hd.unique (hf.congr_of_eventuallyEq (Eventually.of_forall (hn.edge_pressure_eq t)))
  rw [stretchWeight] at he
  have hb := B_pos (stretch_mem x)
  have hp : deriv (inverseSlope (quantile d n) t) (tanh x) =
      deriv (edgePressure d n t) x - 2*tanh x*edgePressure d n t x := by
    apply mul_right_cancel₀ hb.ne'
    linarith only [he]
  refine (hn.position_time t (stretch_mem x)).congr_deriv ?_
  rw [hp,edgeFlux,edgeDrift]
  ring

theorem edge_cost_rate (hc : ClassicalOn ε η univ Y) (hε : 0 < ε) (hη : 0 < η)
    (t x : ℝ) :
    HasDerivAt (fun s => levelCost (Y s) (tanh x) / stretchWeight x)
      (F (electric Y t) + 2*ε*edgePressure d n t x) t := by
  refine ((hn.cost_deriv hc hε hη t (stretch_mem x)).div_const (stretchWeight x)).congr_deriv ?_
  rw [hn.stateP_eq t (stretch_mem x),← hn.edge_pressure_eq,stretchWeight]
  have hb := B_pos (stretch_mem x)
  field_simp

/-- The same average at each level, including the negative half. -/
theorem edge_mean (hc : ClassicalOn ε η univ Y) (hε : 0 < ε) (hη : 0 < η)
    (ht : 0 < T) (hp : Function.Periodic Y T) (x : ℝ) :
    (∫ t in (0:ℝ)..T, edgePressure d n t x) = T * edgeRate ε Y T := by
  have hf : Continuous (fun t => F (electric Y t)) := continuous_const.mul hc.field_cont
  have hp' : Continuous (fun t => edgePressure d n t x) :=
    Edge.Profile.timeSlice hn.edge_pressure_smooth.continuous x
  have h₁ := hf.intervalIntegrable (μ := volume) 0 T
  have h₂ := (hp'.intervalIntegrable (μ := volume) 0 T).const_mul (2*ε)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hn.edge_cost_rate hc hε hη t x) (h₁.add h₂)
  have he := hp 0
  rw [zero_add] at he
  rw [he,sub_self,intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul] at hi
  apply mul_left_cancel₀ (show 2*ε ≠ 0 by positivity)
  linarith only [hi,edgeRate_identity hε ht Y]

end FullProfile
end PeriodicFronts

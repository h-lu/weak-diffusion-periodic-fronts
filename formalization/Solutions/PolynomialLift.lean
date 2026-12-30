module
public import Solutions.LiftMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An analytic flux agreeing with n(1−n) on every physical slice
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

open STLC3
variable {d : ℝ} {q : D d} {z : LiftSpace}

def massMobility (z : LiftSpace) : L1 :=
  refMobility_int.toL1 _ + timesL (slopeClass-tailClass z.2) (spatial z-refExcess)

def tailMobility (z : LiftSpace) : TailSpace :=
  refMobility + slopeAction z.2 - z.2*z.2

def transportLift (z : LiftSpace) : LiftSpace :=
  F (scalar z) • pack (massMobility z) 0 (tailMobility z)

def driveLift (ε η : ℝ) (z : LiftSpace) : LiftSpace :=
  pack (refSource ε) (η⁻¹ * drive z.1) (ε • refCurvature)

theorem massMobility_analytic (z : LiftSpace) : AnalyticAt ℝ massMobility z := by
  have hn : AnalyticAt ℝ (fun w : LiftSpace => slopeClass-tailClass w.2) z :=
    analyticAt_const.sub ((tailClass.analyticAt _).comp (analytic_snd _))
  have hs : AnalyticAt ℝ (fun w => spatial w-refExcess) z :=
    (spatial.analyticAt _).sub analyticAt_const
  exact analyticAt_const.add (analytic_eval ((timesL.analyticAt _).comp hn) hs)

theorem tailMobility_analytic (z : LiftSpace) : AnalyticAt ℝ tailMobility z := by
  have hf := tail.analyticAt z
  have h := analytic_eval (((ContinuousLinearMap.mul ℝ TailSpace).analyticAt _).comp hf) hf
  exact (analyticAt_const.add ((slopeAction.analyticAt _).comp hf)).sub h

theorem pack_analytic {u : LiftSpace → L1} {r : LiftSpace → ℝ} {f : LiftSpace → TailSpace}
    (hu : AnalyticAt ℝ u z) (hr : AnalyticAt ℝ r z) (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun w => pack (u w) (r w) (f w)) z :=
  (((WithLp.prodContinuousLinearEquiv 1 ℝ L1 ℝ).symm.toContinuousLinearMap.analyticAt _).comp
    (hu.prod hr)).prod hf

theorem transport_analytic (z : LiftSpace) : AnalyticAt ℝ transportLift z := by
  have hs : AnalyticAt ℝ (fun w => F (scalar w)) z :=
    analyticAt_const.mul (scalar.analyticAt _)
  exact hs.smul (pack_analytic (massMobility_analytic z) analyticAt_const
    (tailMobility_analytic z))

theorem drive_analytic (z : LiftSpace) : AnalyticAt ℝ (fun w : LiftSpace => drive w.1) z := by
  have hp : AnalyticAt ℝ (fun w => scalar w + 3/50) z :=
    (scalar.analyticAt z).add analyticAt_const
  have hr : AnalyticAt ℝ (fun w => R (scalar w)) z :=
    (analyticAt_const.add (analyticAt_const.mul hp)).sub (analyticAt_const.mul (hp.pow 3))
  have hm := ((partialMass (Iio 0)).analyticAt _).comp (spatial.analyticAt z)
  exact analyticAt_const.mul (hr.sub (analyticAt_const.mul hm))

theorem driveLift_analytic (ε η : ℝ) (z : LiftSpace) : AnalyticAt ℝ (driveLift ε η) z :=
  pack_analytic analyticAt_const (analyticAt_const.mul (drive_analytic z)) analyticAt_const

theorem Fits.transport_version (h : Fits q z) :
    (massMobility z : ℝ → ℝ) =ᵐ[volume] tailMobility z := by
  have hu := mem_matched.mp h.matched_sub
  change ((spatial z-refExcess : L1) : ℝ → ℝ) =ᵐ[volume] (z.2-(0:TailSpace)) at hu
  have hm : ((spatial z-refExcess : L1) : ℝ → ℝ) =ᵐ[volume] z.2 := by
    filter_upwards [hu] with x hx
    exact hx.trans (sub_zero (z.2 x))
  unfold massMobility
  filter_upwards [Lp.coeFn_add (refMobility_int.toL1 _)
    (timesL (slopeClass-tailClass z.2) (spatial z-refExcess)),
    refMobility_int.coeFn_toL1,timesL_ae (slopeClass-tailClass z.2) (spatial z-refExcess),
    Lp.coeFn_sub slopeClass (tailClass z.2),slopeClass_ae,tailClass_ae z.2,hm]
    with x hx h₀ h₁ h₂ h₃ h₄ h₅
  rw [hx,Pi.add_apply,h₀,h₁,h₂,Pi.sub_apply,h₃,h₄,h₅]
  change refMobility x + (slopeFactor x - z.2 x)*z.2 x =
    refMobility x + slopeFactor x * z.2 x - z.2 x*z.2 x
  ring

theorem Fits.transport_matched (h : Fits q z) : transportLift z ∈ matched :=
  matched.smul_mem _ ((mem_matched (v := pack (massMobility z) 0 (tailMobility z))).mpr
    h.transport_version)

theorem drive_matched (ε η : ℝ) (z : LiftSpace) : driveLift ε η z ∈ matched := by
  have hh := refSource_ae ε
  rw [ref_second] at hh
  exact mem_matched.mpr hh

theorem Fits.transport_spatial (h : Fits q z) : spatial (transportLift z) = advect q.val := by
  change F z.1.snd • massMobility z = _
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (F z.1.snd) (massMobility z),h.transport_version,
    h.2,advect_physical q] with x hx hm hz ha
  rw [hx,Pi.smul_apply,smul_eq_mul,ha,hm,h.1]
  change F (field q) * (ref x*(1-ref x)+slopeFactor x*z.2 x-z.2 x*z.2 x) = _
  rw [hz,slopeFactor]
  ring

theorem Fits.drive_value (h : Fits q z) (ε η : ℝ) :
    scalar (driveLift ε η z) = η⁻¹ * drive q.val := by
  change η⁻¹ * drive z.1 = _
  rw [h.1]

end FieldCone
end PeriodicFronts

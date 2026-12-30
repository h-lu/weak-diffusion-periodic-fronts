module
public import Solutions.ResponseOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovery of the exact physical-time forcing and feedback integrals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

variable {ε η T u : ℝ} {v : Sources} {Q : ℝ → Ambient}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

theorem scale_history (hT : 0 < T) (t : Tick) (f : ℝ → B) :
    (∫ r in Ioo 0 (T*t), f r) =
      T • ∫ u in Ioo (0:ℝ) 1, (t:ℝ) • f (T*t*u) := by
  rw [integral_smul,smul_smul,setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set (s := Ioo (0:ℝ) 1) Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (mul_nonneg hT.le t.property.1),
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]

def loadAt (ε T : ℝ) (v : Sources) (t : Tick) (u : ℝ) : LiftSpace :=
  (t:ℝ) • Lag.sample (heatL ε T) v.1 t u +
    √(t:ℝ) • ((1/√(1-u)) • Lag.sample (heatXL ε T) v.2 t u)

theorem project_load (ε T : ℝ) (v : Sources) (t : Tick) (L : LiftSpace →L[ℝ] B) :
    L (propagation ε T v t) =
      T • ∫ u in Ioo (0:ℝ) 1, L (loadAt ε T v t u) := by
  have hi := (Lag.regular.integrable (heatL ε T) v.1 t).integrable.smul (Lag.regular.scale t)
  have hj := (Lag.singular.integrable (heatXL ε T) v.2 t).integrable.smul (Lag.singular.scale t)
  rw [propagation_apply,map_smul,Lag.operator_apply,Lag.operator_apply,Lag.collect,Lag.collect,
    ← integral_smul (Lag.regular.scale t) (_ : ℝ → LiftSpace),
    ← integral_smul (Lag.singular.scale t) (_ : ℝ → LiftSpace)]
  have he := integral_add hi hj
  simp only [Pi.smul_apply] at he
  rw [← he]
  apply congrArg (T • ·)
  refine (L.integral_comp_comm (hi.add hj)).symm.trans ?_
  simp only [Pi.add_apply,Pi.smul_apply,Lag.integrand,Lag.regular,Lag.singular,loadAt,
    ContinuousMap.coe_mk,one_smul]

def Sourced (ε η T : ℝ) (Q : ℝ → Ambient) (v : Sources) : Prop :=
  ∀ t : Tick, spatial (v.1 t) = refSource ε ∧ scalar (v.1 t) = η⁻¹ * drive (Q (T*t)) ∧
    spatial (v.2 t) = advect (Q (T*t))

theorem spatial_load (hε : 0 < ε) (hT : 0 < T) (hv : Sourced ε η T Q v)
    {t : Tick} (ht : 0 < (t:ℝ)) (hu : u ∈ Ioo (0:ℝ) 1) :
    spatial (loadAt ε T v t u) =
      (t:ℝ) • heatForcing ε (T*t-T*t*u) (Q (T*t*u)) := by
  have hu' := sub_pos.mpr hu.2
  have hs := mul_pos ht hu'
  obtain ⟨ha,_,hc⟩ := hv (tick (t*u))
  rw [tick_mul t hu,← mul_assoc] at hc
  have he : √(t:ℝ) * ((1/√(1-u)) * √((t:ℝ)*(1-u))) = t := by
    rw [sqrt_mul ht.le]
    have hh := sqrt_pos.mpr hu'
    rw [show (1/√(1-u)) * (√(t:ℝ)*√(1-u)) = √(t:ℝ) by field_simp,
      mul_self_sqrt ht.le]
  rw [loadAt,map_add,map_smul,map_smul,map_smul,Lag.sample,Lag.sample,
    blend_heat_spatial hε hT hs,blend_heatX_spatial hε hT hs,ha,hc,
    smul_smul,smul_smul,mul_assoc (√(t:ℝ)),he,heatForcing,show T*t-T*t*u = T*((t:ℝ)*(1-u)) by ring,
    smul_add,add_comm]

theorem scalar_load (hε : 0 < ε) (hT : 0 < T) (hv : Sourced ε η T Q v)
    (t : Tick) (hu : u ∈ Ioo (0:ℝ) 1) :
    scalar (loadAt ε T v t u) = (t:ℝ) • (η⁻¹ * drive (Q (T*t*u))) := by
  have hh := (hv (tick (t*u))).2.1
  rw [tick_mul t hu,← mul_assoc] at hh
  rw [loadAt,map_add,map_smul,map_smul,map_smul,Lag.sample,Lag.sample,
    blend_heat_scalar hε hT,blend_heatX_scalar hε hT,hh,smul_zero,smul_zero,add_zero]

theorem propagation_spatial (hε : 0 < ε) (hT : 0 < T) (hv : Sourced ε η T Q v)
    {t : Tick} (ht : 0 < (t:ℝ)) :
    spatial (propagation ε T v t) = sourceL ε (T*t) Q := by
  rw [project_load,sourceL,scale_history hT t]
  exact congrArg (T • ·) (setIntegral_congr_fun measurableSet_Ioo
    (fun _ hu => spatial_load hε hT hv ht hu))

theorem propagation_scalar (hε : 0 < ε) (hT : 0 < T) (hv : Sourced ε η T Q v)
    (t : Tick) :
    scalar (propagation ε T v t) = η⁻¹ * ∫ r in Ioo 0 (T*t), drive (Q r) := by
  rw [project_load,← integral_const_mul,scale_history hT t]
  exact congrArg (T • ·) (setIntegral_congr_fun measurableSet_Ioo
    (fun _ hu => scalar_load hε hT hv t hu))

theorem propagation_initial (ε T : ℝ) (v : Sources) {t : Tick} (ht : (t:ℝ) = 0) :
    propagation ε T v t = 0 := by
  rw [propagation_apply,Lag.operator_apply,Lag.operator_apply,Lag.collect,Lag.collect]
  simp only [Lag.regular,Lag.singular,ContinuousMap.coe_mk,ht,sqrt_zero,zero_smul,add_zero,
    smul_zero]

end FieldCone
end PeriodicFronts

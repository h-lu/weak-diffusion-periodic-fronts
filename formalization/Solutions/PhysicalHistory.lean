module
public import Solutions.HistoryTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact rescaled mild equation for the physical curve in the two norms
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

open STLC3
variable {d ε η t T : ℝ} {q : D d} {w z : LiftSpace} {v : Sources}
variable (hε : 0 < ε) (hη : 0 < η)

/-- The V in the analytic operator equation only needs a germ. Its definition
on the germ agrees with the polynomial physical flux at every time. -/
def Germ (ε η : ℝ) (z : LiftSpace) (V : History → Sources) : Prop :=
  AnalyticAt ℝ V 0 ∧ ∀ᶠ y in 𝓝 (0:History), ∀ r : Tick,
    (V y).1 r = driveLift ε η (y r + z) ∧ (V y).2 r = transportLift (y r + z)

theorem flux_germ (ε η : ℝ) (z : LiftSpace) : ∃ V, Germ ε η z V := by
  have hh : AnalyticAt ℝ (fun u : LiftSpace => u + z) 0 := analyticAt_id.add analyticAt_const
  obtain ⟨f,hf,hf'⟩ := Superposition.analytic Tick ((driveLift_analytic ε η _).comp hh)
  obtain ⟨g,hg,hg'⟩ := Superposition.analytic Tick ((transport_analytic _).comp hh)
  refine ⟨fun y => (f y,g y),hf.prod hg,?_⟩
  filter_upwards [hf',hg'] with y hy hy'
  exact fun r => ⟨hy r,hy' r⟩

theorem true_response (hw : Fits q w) (hT : 0 < T)
    (hv : Sourced ε η T (ambientFlow hε hη q.val) v)
    (h₁ : ∀ t, v.1 t ∈ matched) (h₂ : ∀ t, v.2 t ∈ matched) (r : Tick) :
    path hε hη hw hT r - origin = freePath (heatL ε T) (w-origin) r +
      propagation ε T v r := by
  rw [freePath_apply]
  rcases r.property.1.eq_or_lt with hr|hr
  · change joint hε hη q w (T*r) - origin = _
    rw [propagation_initial _ _ _ hr.symm,← hr,mul_zero,joint_zero,
      blend_heat_zero hε hT,add_zero]
  have hs := mul_pos hT hr
  have hp := path_fits hε hη hw hT r
  have hu : spatial (path hε hη hw hT r) = (ambientFlow hε hη q.val (T*r)).fst :=
    congrArg WithLp.fst hp.1
  have he : scalar (path hε hη hw hT r) = (ambientFlow hε hη q.val (T*r)).snd :=
    congrArg WithLp.snd hp.1
  have ha := ambientFlow_law hε hη q.val hs
  refine matched_ext hp.matched_sub
    (matched.add_mem (blend_matched _ _ hw.matched_sub)
      (propagation_matched _ _ h₁ h₂ r)) ?_ ?_
  · rw [map_sub,hu,map_add,blend_heat_spatial hε hT hr,propagation_spatial hε hT hv hr]
    have hh : spatial (w-origin) = q.val.fst-refExcess := by
      change w.1.fst-refExcess = _
      rw [hw.1]
    rw [hh]
    exact ha.1
  · rw [map_sub,he,map_add,blend_heat_scalar hε hT,propagation_scalar hε hT hv]
    have hh : scalar (w-origin) = q.val.snd := by
      change w.1.snd-0 = _
      rw [hw.1,sub_zero]
    rw [hh,show scalar origin = 0 from rfl,sub_zero]
    exact congrArg WithLp.snd ((law_iff_advance hη hs).mp ha)

theorem true_history (hw : Fits q w) (hT : 0 < T)
    (hv : ∀ r, v.1 r = driveLift ε η (deltaPath hε hη z hw hT r + z) ∧
      v.2 r = transportLift (deltaPath hε hη z hw hT r + z)) :
    deltaPath hε hη z hw hT =
      initialPath ε z (w,T) + propagation ε T v := by
  have hh (r : Tick) : deltaPath hε hη z hw hT r + z = path hε hη hw hT r :=
    sub_add_cancel _ _
  simp_rw [hh] at hv
  have hs : Sourced ε η T (ambientFlow hε hη q.val) v := by
    intro r
    have hr := path_fits hε hη hw hT r
    rw [(hv r).1,(hv r).2]
    exact ⟨rfl,hr.drive_value ε η,hr.transport_spatial⟩
  have h₁ : ∀ r, v.1 r ∈ matched := fun r => by rw [(hv r).1]; exact drive_matched _ _ _
  have h₂ : ∀ r, v.2 r ∈ matched := fun r => by
    rw [(hv r).2]
    exact (path_fits hε hη hw hT r).transport_matched
  ext1 r
  change path hε hη hw hT r - z = origin-z + freePath (heatL ε T) (w-origin) r +
    propagation ε T v r
  rw [add_assoc,← true_response hε hη hw hT hs h₁ h₂ r]
  abel

end FieldCone
end PeriodicFronts

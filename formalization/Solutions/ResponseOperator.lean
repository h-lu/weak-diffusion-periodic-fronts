module
public import Solutions.TimeConvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A small analytic operator with no differentiability condition at zero
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

open STLC3

/-- Select the canonical normed group projections for these iterated function spaces. -/
scoped instance historyAdd : AddCommGroup History :=
  (inferInstance : NormedAddCommGroup History).toAddCommGroup

scoped instance historyMonoid : AddCommMonoid History := historyAdd.toAddCommMonoid
scoped instance historyPlain : AddMonoid History := historyMonoid.toAddMonoid
scoped instance historyGroup' : AddGroup History := historyAdd.toAddGroup
scoped instance historyModule : Module ℝ History := (inferInstance : NormedSpace ℝ History).toModule
scoped instance sourcesAdd : AddCommGroup Sources :=
  (inferInstance : NormedAddCommGroup Sources).toAddCommGroup
scoped instance sourcesMonoid : AddCommMonoid Sources := sourcesAdd.toAddCommMonoid
scoped instance sourcesModule : Module ℝ Sources := (inferInstance : NormedSpace ℝ Sources).toModule

/-- Use the normed-space structures for both variables of the operator norm. -/
abbrev NormedOp (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

abbrev HistoryResponse := NormedOp Sources History

def ordinary : NormedOp L1 HistoryResponse :=
  ((ContinuousLinearMap.compL ℝ Sources History History).flip
    (ContinuousLinearMap.fst ℝ History History)).comp Lag.regular.operator

def divergent : NormedOp L1 HistoryResponse :=
  ((ContinuousLinearMap.compL ℝ Sources History History).flip
    (ContinuousLinearMap.snd ℝ History History)).comp Lag.singular.operator

def propagation (ε T : ℝ) : HistoryResponse :=
  ordinary (T • heatL ε T) + divergent (T • heatXL ε T)

theorem propagation_apply (ε T : ℝ) (v : Sources) (t : Tick) :
    propagation ε T v t = T •
      (Lag.regular.operator (heatL ε T) v.1 t + Lag.singular.operator (heatXL ε T) v.2 t) := by
  unfold propagation
  rw [map_smul,map_smul,smul_add T (_ : LiftSpace) (_ : LiftSpace)]
  rfl

theorem propagation_matched (ε T : ℝ) {v : Sources}
    (h : ∀ t, v.1 t ∈ matched) (h' : ∀ t, v.2 t ∈ matched) (t : Tick) :
    propagation ε T v t ∈ matched := by
  rw [propagation_apply]
  exact matched.smul_mem _ (matched.add_mem (Lag.regular.operator_matched _ _ _ h)
    (Lag.singular.operator_matched _ _ _ h'))

variable {ε T : ℝ}
theorem propagation_analytic (hε : 0 < ε) (hT : 0 < T) :
    AnalyticAt ℝ (propagation ε) T :=
  ((ordinary.analyticAt _).comp (analyticAt_id.smul (heatL_analytic hε hT))).add
    ((divergent.analyticAt _).comp (analyticAt_id.smul (heatXL_analytic hε hT)))

theorem propagation_zero (hε : 0 < ε) :
    Tendsto (propagation ε) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun t => t • heatL ε t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h,heatL_norm hε h,mul_one,id_eq]
  have hs : Tendsto (fun t => t • heatXL ε t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : Continuous (fun t : ℝ => √t * heatCost ε) := by fun_prop
    have hh := hc.tendsto 0
    rw [sqrt_zero,zero_mul] at hh
    refine (hh.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h,heatXL_norm hε h,← mul_div_assoc,
      eq_div_iff (sqrt_pos.mpr h).ne',mul_right_comm,mul_self_sqrt h.le]
  have hh := ((ordinary.continuous.tendsto _).comp hr).add
    ((divergent.continuous.tendsto _).comp hs)
  rw [map_zero,map_zero,add_zero] at hh
  exact hh

def initialPath (ε : ℝ) (z : LiftSpace) (p : LiftSpace × ℝ) : History :=
  ContinuousMap.const Tick (origin-z) + freePath (heatL ε p.2) (p.1-origin)

def equationData (ε : ℝ) (z : LiftSpace) (p : LiftSpace × ℝ) : HistoryResponse × History :=
  (propagation ε p.2,initialPath ε z p)

theorem data_analytic (hε : 0 < ε) (z : LiftSpace) {p : LiftSpace × ℝ}
    (hp : 0 < p.2) : AnalyticAt ℝ (equationData ε z) p := by
  let free : NormedOp L1 (NormedOp LiftSpace History) := freePath
  have hu : AnalyticAt ℝ (fun w : LiftSpace × ℝ => free (heatL ε w.2)) p :=
    (free.analyticAt _).comp ((heatL_analytic hε hp).comp (analytic_snd _))
  have hv : AnalyticAt ℝ (fun w : LiftSpace × ℝ => w.1-origin) p :=
    (analytic_fst _).sub analyticAt_const
  exact ((propagation_analytic hε hp).comp (analytic_snd _)).prod
    (analyticAt_const.add (analytic_eval hu hv))

end FieldCone
end PeriodicFronts

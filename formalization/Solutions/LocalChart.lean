module
public import Solutions.PhysicalHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Analytic representations on a uniform short interval along the physical slice
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

open STLC3
variable {d ε η : ℝ} {z : LiftSpace}
variable (hε : 0 < ε) (hη : 0 < η)

abbrev Inputs := HistoryResponse × History

theorem near_small {P : Inputs → Prop} (h : ∀ᶠ b in 𝓝 (0:Inputs), P b)
    (z : LiftSpace) (d : ℝ) :
    ∀ᶠ p in 𝓝 (z,(0:ℝ)), ∀ (hT : 0 < p.2) (q : D d) (hw : Fits q p.1),
      P (propagation ε p.2,deltaPath hε hη z hw hT) := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  have hl := eventually_nhdsWithin_iff.mp
    ((propagation_zero hε).eventually (Metric.ball_mem_nhds _ hr))
  filter_upwards [(continuous_snd.tendsto (z,(0:ℝ))).eventually hl,
    small_history hε hη z d hr] with p hp hv
  intro hT q hw
  apply hh
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨hp hT,(dist_zero_right (deltaPath hε hη z hw hT)).trans_lt (hv hT q hw)⟩

def recover (V : History → Sources) (b : Inputs) : Inputs :=
  (b.1,b.2-b.1 (V b.2))

theorem recover_cont {V : History → Sources} (hv : AnalyticAt ℝ V 0) :
    Tendsto (recover V) (𝓝 0) (𝓝 0) := by
  have hf := analytic_fst (0:Inputs)
  have hg := analytic_snd (0:Inputs)
  have ha : AnalyticAt ℝ (recover V) 0 :=
    hf.prod (hg.sub (analytic_eval hf (hv.comp (f := Prod.snd) hg)))
  have he : recover V 0 = 0 := by simp [recover]
  simpa only [he] using ha.continuousAt.tendsto

/-- The recovery identity identifies the analytic solution with every nearby
actual physical path, even when the data range has empty ambient interior. -/
theorem analytic_solver (z : LiftSpace) (d : ℝ) :
    ∃ S : Inputs → History, ∀ᶠ p in 𝓝 (z,(0:ℝ)),
      ∀ (hT : 0 < p.2) (q : D d) (hw : Fits q p.1),
        AnalyticAt ℝ S (equationData ε z p) ∧
          S (equationData ε z p) = deltaPath hε hη z hw hT := by
  obtain ⟨V,hv,hv'⟩ := flux_germ ε η z
  obtain ⟨S,hs,_,_,hr⟩ := OperatorEquation.solve hv
  have hh : ∀ᶠ b in 𝓝 (0:Inputs),
      (∀ r, (V b.2).1 r = driveLift ε η (b.2 r+z) ∧
        (V b.2).2 r = transportLift (b.2 r+z)) ∧
      AnalyticAt ℝ S (recover V b) ∧ S (recover V b) = b.2 :=
    ((continuous_snd.tendsto (0:Inputs)).eventually hv').and
      (((recover_cont hv).eventually hs.eventually_analyticAt).and hr)
  refine ⟨S,?_⟩
  filter_upwards [near_small hε hη hh z d] with p hp
  intro hT q hw
  obtain ⟨he,ha,hb⟩ := hp hT q hw
  let y := deltaPath hε hη z hw hT
  have hy : y = initialPath ε z p + propagation ε p.2 (V y) :=
    true_history hε hη hw hT (z := z) (v := V y) he
  have hc : recover V (propagation ε p.2,y) = equationData ε z p := by
    exact Prod.ext rfl (sub_eq_of_eq_add hy)
  rw [← hc]
  exact ⟨ha,hb⟩

def endpoint : Tick := ⟨1,zero_le_one,le_rfl⟩

theorem local_patch (z : LiftSpace) (d : ℝ) :
    ∀ᶠ p in 𝓝 (z,(0:ℝ)), 0 < p.2 → ∀ q : D d, Fits q p.1 →
      Patch hε hη d p.1 p.2 := by
  obtain ⟨S,hs⟩ := analytic_solver hε hη z d
  filter_upwards [hs.eventually_nhds] with p hp
  intro hT q hw
  let E : NormedOp History LiftSpace := ContinuousMap.evalCLM ℝ endpoint
  let F : LiftSpace × ℝ → LiftSpace := fun x => E (S (equationData ε z x)) + z
  have ha := (hp.self_of_nhds hT q hw).1.comp (data_analytic hε z hT)
  have hf : AnalyticAt ℝ F p := ((E.analyticAt _).comp ha).add analyticAt_const
  refine ⟨F,hf,?_⟩
  filter_upwards [hp,(continuous_snd.tendsto p).eventually (lt_mem_nhds hT)] with y hy hy'
  intro q' hq'
  change E (S (equationData ε z y)) + z = _
  rw [(hy hy' q' hq').2]
  change joint hε hη q' y.1 (y.2*1)-z+z = _
  rw [sub_add_cancel,mul_one,joint_pos hε hη _ _ hy']

theorem local_radius (z : LiftSpace) (d : ℝ) :
    ∃ r > 0, ∀ w : LiftSpace, dist w z < r → ∀ t ∈ Ioo (0:ℝ) r,
      ∀ q : D d, Fits q w → Patch hε hη d w t := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (local_patch hε hη z d)
  refine ⟨r,hr,fun w hw t ht => hh (y := (w,t)) ?_ ht.1⟩
  rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht.1]
  exact max_lt hw ht.2

end FieldCone
end PeriodicFronts

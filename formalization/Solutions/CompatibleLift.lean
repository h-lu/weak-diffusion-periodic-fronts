module
public import Solutions.LiftedAction
public import Solutions.HeatTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Agreement of the two spatial coordinates under Bochner integration
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

def spatial : LiftSpace →L[ℝ] L1 :=
  (WithLp.fstL 1 ℝ L1 ℝ).comp (ContinuousLinearMap.fst ℝ Ambient TailSpace)

def scalar : LiftSpace →L[ℝ] ℝ :=
  (WithLp.sndL 1 ℝ L1 ℝ).comp (ContinuousLinearMap.fst ℝ Ambient TailSpace)

def tail : LiftSpace →L[ℝ] TailSpace := ContinuousLinearMap.snd ℝ Ambient TailSpace
def pack (u : L1) (r : ℝ) (f : TailSpace) : LiftSpace := (WithLp.toLp 1 (u,r), f)
def origin : LiftSpace := pack refExcess 0 0

theorem tail_point (f : TailSpace) (x : ℝ) : |f x| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact f.toBCF.norm_coe_le_norm x

theorem tail_bound {f : TailSpace} {C : ℝ} (h : ∀ x, |f x| ≤ C) : ‖f‖ ≤ C := by
  change ‖f.toBCF‖ ≤ C
  rw [BoundedContinuousFunction.norm_le_of_nonempty]
  exact fun x => (Real.norm_eq_abs _).trans_le (h x)

def atPoint (x : ℝ) : TailSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by rw [one_mul]; exact (Real.norm_eq_abs _).trans_le (tail_point f x)

def matched : Submodule ℝ LiftSpace where
  carrier := {z | (z.1.fst : ℝ → ℝ) =ᵐ[volume] z.2}
  zero_mem' := Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)
  add_mem' := by
    intro z w hz hw
    exact (Lp.coeFn_add z.1.fst w.1.fst).trans (EventuallyEq.add hz hw)
  smul_mem' := by
    intro r z hz
    change (z.1.fst : ℝ → ℝ) =ᵐ[volume] z.2 at hz
    refine (Lp.coeFn_smul r z.1.fst).trans ?_
    filter_upwards [hz] with x hx
    exact congrArg (fun y : ℝ => r • y) hx

theorem mem_matched {v : LiftSpace} :
    v ∈ matched ↔ (v.1.fst : ℝ → ℝ) =ᵐ[volume] v.2 := Iff.rfl

theorem closed_matched : IsClosed (matched : Set LiftSpace) := by
  apply IsSeqClosed.isClosed
  intro u z hu h
  have hf : Tendsto (fun n => (u n).1.fst) atTop (𝓝 z.1.fst) :=
    (spatial.continuous.tendsto _).comp h
  obtain ⟨φ,hφ,he⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  apply mem_matched.mpr
  filter_upwards [he,ae_all_iff.mpr (fun n => mem_matched.mp (hu (φ n)))] with x hx hy
  have hv : Tendsto (fun n => (u (φ n)).2 x) atTop (𝓝 (z.2 x)) :=
    ((atPoint x).continuous.tendsto _).comp ((continuous_snd.tendsto z).comp (h.comp hφ.tendsto_atTop))
  exact tendsto_nhds_unique (hx.congr hy) hv

open scoped QuotientGroup in
theorem integral_matched {μ : Measure ℝ} {v : ℝ → LiftSpace}
    (hi : Integrable v μ) (h : ∀ᵐ x ∂μ, v x ∈ matched) :
    (∫ x, v x ∂μ) ∈ matched := by
  let : IsClosed (matched : Set LiftSpace) := closed_matched
  have he : (fun x => matched.mkQL (v x)) =ᵐ[μ] fun _ => 0 :=
    h.mono fun _ hx => (Submodule.Quotient.mk_eq_zero matched).mpr hx
  suffices matched.mkQL (∫ x, v x ∂μ) = 0 from (Submodule.Quotient.mk_eq_zero matched).mp this
  refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := LiftSpace ⧸ matched)
    matched.mkQL hi).symm.trans ?_
  rw [integral_congr_ae he, integral_zero]

theorem matched_ext {z w : LiftSpace} (hz : z ∈ matched) (hw : w ∈ matched)
    (hu : spatial z = spatial w) (he : scalar z = scalar w) : z = w := by
  apply Prod.ext
  · exact WithLp.ofLp_injective 1 (Prod.ext hu he)
  · have hp := mem_matched.mp hz
    change z.1.fst = w.1.fst at hu
    rw [hu] at hp
    ext x
    exact congrFun (Measure.eq_of_ae_eq (hp.symm.trans (mem_matched.mp hw))
      (map_continuous z.2) (map_continuous w.2)) x

theorem Fits.matched_sub {d : ℝ} {q : D d} {z : LiftSpace} (h : Fits q z) :
    z - origin ∈ matched := by
  rw [mem_matched]
  change ((z.1.fst - refExcess : L1) : ℝ → ℝ) =ᵐ[volume] (z.2 - (0 : TailSpace))
  rw [h.1]
  filter_upwards [(ref_sub_ae q).trans h.2.symm] with x hx
  exact hx.trans (sub_zero (z.2 x)).symm

end FieldCone
end PeriodicFronts

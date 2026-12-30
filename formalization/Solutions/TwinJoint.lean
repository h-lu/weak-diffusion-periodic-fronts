module
public import Solutions.TwinEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint smoothness of the inverse slope and of spatial differentiation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

variable {S T : Set ℝ} {U : ST} {P : Series d}

def Joint (S : Set ℝ) (U : ST) :=
  ∀ t ∈ S, ∀ y ∈ openLevels, ContDiffAt ℝ ∞ (Function.uncurry U) (t,y)

theorem Joint.smooth (hj : Joint S U) :
    ContDiffOn ℝ ∞ (Function.uncurry U) (S ×ˢ openLevels) :=
  fun _ hz => (hj _ hz.1 _ hz.2).contDiffWithinAt

theorem Joint.spatial (hj : Joint S U) (hs : IsOpen S) :
    Joint S (fun t => deriv (U t)) := by
  intro t ht x hx
  have hd := ((hj t ht x hx).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds (hs.mem_nhds ht) (isOpen_Ioo.mem_nhds hx)] with z hz
  exact (deriv_space_component (f := Function.uncurry U)
    ((hj z.1 hz.1 z.2 hz.2).differentiableAt (by simp))).deriv

theorem Joint.restore (hj : Joint S U) (hs : IsOpen S) :
    Joint S (fun t => Twin.restore (U t)) := by
  intro t ht x hx
  have hu : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => U z.1 0) (t,x) :=
    (hj _ ht _ (levels_open zero_level)).comp (t,x) (f := fun z : ℝ × ℝ => (z.1,0))
      (contDiffAt_fst.prodMk contDiffAt_const)
  exact (((hj.spatial hs).spatial hs) t ht x hx).add (contDiffAt_const.mul hu)

theorem Joint.clock (hj : Joint S U) (hf : ∀ t ∈ T, ContDiffAt ℝ ∞ f t) (hm : MapsTo f T S) :
    Joint T (fun t => U (f t)) := by
  intro t ht x hx
  exact (hj _ (hm ht) x hx).comp (t,x) (f := fun z : ℝ × ℝ => (f z.1,z.2))
    (((hf t ht).comp (t,x) contDiffAt_fst).prodMk contDiffAt_snd)

theorem joint_weight (p : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => B z.2) p :=
  contDiffAt_const.sub (contDiffAt_snd.pow 2)

namespace Series.Legal
variable (hp : P.Legal W ε η)
include hp

theorem slope_joint : Joint univ (Plan.slope P.Q) := by
  have hh : Joint univ P.Q := fun t ht x hx =>
    hp.inv.1.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (t,x) ∈ univ ×ˢ openLevels from ⟨ht,hx⟩))
  exact hh.spatial isOpen_univ

theorem shift_joint (he : 0 < ε) (hη : 0 < η) : ContDiff ℝ ∞ (shift P.Q) := by
  obtain ⟨n,hn⟩ := hp.alt.2.1.fullProfile he hη
  have hh : shift P.Q = shift (quantile d n) :=
    funext fun t => (hp.inv.radius hn t).trans (hn.stateR_eq t)
  rw [hh]
  exact hn.shift_smooth hp.alt.2.1.1 he hη

theorem centered_joint (he : 0 < ε) (hη : 0 < η) : Joint univ (centered P.Q) := by
  intro t ht x hx
  exact (hp.slope_joint t ht x hx).sub
    ((hp.shift_joint he hη).contDiffAt.comp (t,x) contDiffAt_fst)

theorem rec_joint (hv : ∀ t, View d k K (centered P.Q t) (sensor P.Y t) (shift P.Q t)
    (P.z t)) : Joint univ (fun t => recSlope (Plan.slope P.Q t)) := by
  intro t ht x hx
  exact ((joint_weight (t,x)).mul (hp.slope_joint _ ht _ hx)).inv
    (mul_pos (B_pos hx) (Coupling.slope_pos (hv t) hx)).ne'

end Series.Legal

end Twin

end PeriodicFronts

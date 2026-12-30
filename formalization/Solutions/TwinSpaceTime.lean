module
public import Solutions.TwinJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Space-time regularity of the matched coefficients, difference and forcing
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

namespace Coupling
variable {H : Coupling d}

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem lam_smooth (ht : H.regular t) : ContDiffAt ℝ ∞ H.lam t :=
  ((smooth_derivAt (h₀.smooth ht)).sub contDiffAt_const).congr_of_eventuallyEq (lam_near ht)

theorem dr_smooth (ht : H.regular t) : ContDiffAt ℝ ∞ H.dr t :=
  ((h₀.snd.shift_joint h₀.visc h₀.relax).contDiffAt.comp t (h₀.smooth ht)).sub
    (h₀.fst.shift_joint h₀.visc h₀.relax).contDiffAt

theorem dr_cont : Continuous H.dr :=
  ((h₀.snd.shift_joint h₀.visc h₀.relax).continuous.comp h₀.continuous).sub
    (h₀.fst.shift_joint h₀.visc h₀.relax).continuous

theorem diff_cont (t : ℝ) (hx : x ∈ openLevels) :
    ContinuousAt (Function.uncurry H.diff) (t,x) := by
  have hv := h₀.snd.centered_joint h₀.visc h₀.relax (H.f t) (mem_univ _) x hx
  have hu := h₀.fst.centered_joint h₀.visc h₀.relax t (mem_univ _) x hx
  exact (hv.continuousAt.comp (x := (t,x)) (f := fun z : ℝ × ℝ => (H.f z.1,z.2))
    ((h₀.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt).sub hu.continuousAt

theorem diff_joint : Joint {t | H.regular t} H.diff := by
  intro t ht x hx
  have hv := (h₀.snd.centered_joint h₀.visc h₀.relax).clock (f := H.f)
    (T := {t | H.regular t}) (fun _ hu => h₀.smooth hu) (fun _ _ => mem_univ _)
  exact (hv _ ht x hx).sub (h₀.fst.centered_joint h₀.visc h₀.relax _ (mem_univ _) x hx)

theorem press_joint : Joint {t | H.regular t} H.press :=
  (h₀.snd.rec_joint h₀.read₂).clock (fun _ hu => h₀.smooth hu) (fun _ _ => mem_univ _)

theorem coef_joint : Joint {t | H.regular t} H.coef := by
  intro t ht x hx
  exact (h₀.fst.rec_joint h₀.read₁ t (mem_univ _) x hx).mul (h₀.press_joint t ht x hx)

theorem forcing_joint : Joint {t | H.regular t} H.forcing := by
  intro t ht x hx
  have hb := joint_weight (t,x)
  have hu := (h₀.dr_smooth ht).comp (t,x) contDiffAt_fst
  have hv := (h₀.lam_smooth ht).comp (t,x) contDiffAt_fst
  exact (hu.mul ((hb.pow 2).mul (h₀.coef_joint t ht x hx))).sub
    (hv.mul (hb.mul (h₀.press_joint t ht x hx)))

theorem source_joint : Joint {t | H.regular t} H.source :=
  h₀.forcing_joint.restore H.regular_open

end Good

end Coupling

end Twin

end PeriodicFronts

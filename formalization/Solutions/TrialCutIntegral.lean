module
public import Solutions.TrialVelocityTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint integrability of the clipped trial and observed moments
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def cut (U : ℝ → ℝ) (l x : ℝ) := cutWeight l x * U x

def trialPart (f : Shape) (w : ℝ → ℝ) (p l y : ℝ) :=
  ∫ x in Ico 0 y, cut (fun u => velocity f w u p) l x

def actualPart (f : Shape) (l y : ℝ) :=
  ∫ x in Ico y 1, cut (low f) l x

theorem cut_left (hl : 0 < l) (hx : x ≤ 1-l) : cutWeight l x = 1 :=
  min_eq_left ((le_div_iff₀ hl).mpr (by linarith only [hx]))

theorem cut_right (hl : 0 < l) (hx : 1-l ≤ x) : cutWeight l x = (1-x)/l :=
  min_eq_right ((div_le_iff₀ hl).mpr (by linarith only [hx]))

theorem cut_int {U : ℝ → ℝ} (hc : ContinuousOn U levels) (hp : ∀ x ∈ levels, 0 ≤ U x)
    (hm : IntegrableOn (fun x => (1-x)*U x) levels) (hl : 0 < l) :
    IntegrableOn (cut U l) levels := by
  refine (hm.div_const l).mono'
    (((cutWeight_cont l).continuousOn.mul hc).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [cut,Real.norm_of_nonneg (mul_nonneg (cutWeight_mem hl hx.2.le).1 (hp x hx)),
    ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hp x hx)

theorem cut_trial_int (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) (hl : 0 < l) :
    IntegrableOn (cut (fun x => velocity f w x p) l) levels :=
  cut_int (vel_cont hf hw hp) (fun _ hx => (velocity_pos hf hw (levels_open hx) hp).le)
    (weight_int hf hw hp) hl

theorem cut_actual_int (hf : f.Valid d) (hl : 0 < l) : IntegrableOn (cut (low f) l) levels :=
  cut_int (low_cont hf) (actual_balance hf).pos (low_int hf) hl

end TrialFlow

end PeriodicFronts

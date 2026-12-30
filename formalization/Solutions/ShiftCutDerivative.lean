module
public import Solutions.ShiftClipped
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the pressure times the cut value with the width held fixed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def balanceCost (d : ℝ) (f : Shape) (l y : ℝ) :=
  scaledMass d + gap d/(2*l) - actualPart f l y

def cutPrice (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y l : ℝ) :=
  lineIntegral f w p l y + balanceCost d f l y

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem part_deriv (hp : 0 < p) (hl : 0 < l) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => -(u * trialPart f w u l y)) (lineIntegral f w p l y) p := by
  let F := fun u x => -(u * cut (fun x => velocity f w x u) l x)
  have hi (u : ℝ) (hu : 0 < u) : IntegrableOn (F u) (Ico 0 y) :=
    (((cut_trial_int hf hw hu hl).mono_set (inside_closed hy)).const_mul u).neg
  have hj := clipped_int hf hw hp l hy
  have he : (fun u => -(u * trialPart f w u l y)) =
      (fun u => ∫ x in Ico 0 y, F u x) := by
    funext u
    dsimp only [F]
    rw [trialPart,integral_neg,integral_const_mul]
  rw [he,lineIntegral,intervalIntegral.integral_of_le hy.1,← integral_Ico_eq_integral_Ioc]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ico 0 y))
    (F := F) (F' := fun u => clippedLine f w u l)
    (bound := fun _ => 52191/100000 * Sweep.reach f) (Ioi_mem_nhds hp)
    (Eventually.mono (Ioi_mem_nhds hp) fun u hu => (hi u hu).1) (hi p hp) hj.1 ?_
    (integrableOn_const measure_Ico_lt_top.ne) ?_).2
  · exact (ae_restrict_mem measurableSet_Ico).mono fun x hx u hu =>
      (Real.norm_eq_abs _).trans_le (clipped_abs hf hw hu hl (inside_closed hy hx))
  refine (ae_restrict_mem measurableSet_Ico).mono fun x hx u hu => ?_
  have hm := inside_closed hy hx
  rw [clippedLine,extended_eq hf hw hm hu]
  convert (dilation_deriv hf hw hm hu).const_mul (cutWeight l x) using 1
  funext a
  dsimp only [F,TrialFlow.cut]
  ring

theorem cut_deriv (hp : 0 < p) (hl : 0 < l) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => u*cutValue d f w u y l) (-cutPrice d f w p y l) p := by
  have hi := (part_deriv hf hw hp hl hy).fun_add
    ((hasDerivAt_id' p).mul_const (balanceCost d f l y))
  rw [one_mul] at hi
  rw [cutPrice]
  convert hi.neg using 1
  funext u
  dsimp only [Pi.neg_apply,cutValue,balanceCost]
  ring

end ShiftMode

end PeriodicFronts

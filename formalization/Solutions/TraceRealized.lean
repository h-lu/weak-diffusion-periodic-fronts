module
public import Solutions.TraceSegment
public import Solutions.SweepGap
public import Solutions.ObservationKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The inner cost of the deviation and the difference of observed pressures
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open TrialFlow

def field (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  mirrorPress f w x - press f w (f.z sLow)

theorem field_eq (f : Shape) (w : ℝ → ℝ) (hx : x ∈ levels) :
    field f w x = dev f w x :=
  congrArg (· - press f w (f.z sLow)) (mirror_eqOn f w hx)

theorem field_end (hf : f.Valid d) (w : ℝ → ℝ) : field f w (f.z sLow) = 0 := by
  rw [field_eq _ _ (hf.level low_band),dev,sub_self]

theorem field_signal (hf : f.Valid d) (w : ℝ → ℝ) (hs : s ∈ band) :
    field f w (f.z s) = TrialFlow.signal f w s := field_eq _ _ (hf.level hs)

theorem regularity (hr : Regular f w) : Smooth (field f w) := fun _ hx =>
  (hr.smooth.contDiffAt (isOpen_Ioo.mem_nhds (levels_open hx))).sub contDiffAt_const

theorem field_grad (hr : Regular f w) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv (field f w) x = deriv (press f w) x := by
  refine Eq.trans ?_ (mirror_grad _ _ hx)
  exact ((Mix.diff hr.smooth (levels_open (Ioo_subset_Ico_self hx))).sub_const _).deriv

theorem interior (hf : f.Valid d) (hr : Regular f w) :
    cost (field f w) (f.z sLow) = (TrialFlow.trial d f w).Ni ^ 2 := by
  rw [inside_square hf,cost,integral_Ico_eq_integral_Ioo,integral_Ico_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hy := shorter (hf.level low_band) (Ioo_subset_Icc_self hx)
  change density (field f w) x = (TrialFlow.trial d f w).inside x
  rw [density,field_grad hr ⟨hx.1,hy.2⟩,field_eq _ _ hy]
  rfl

theorem Ni_nonneg (d : ℝ) (f : Shape) (w : ℝ → ℝ) : 0 ≤ (TrialFlow.trial d f w).Ni :=
  Real.sqrt_nonneg _

theorem field_segment (hf : f.Valid d) (hr : Regular f w) (ha : 0 ≤ a)
    (hb : b ≤ f.z sLow) (hab : a ≤ b) :
    (field f w b - field f w a)^2 ≤
      (TrialFlow.trial d f w).Ni ^ 2 * (distance b - distance a) := by
  rw [← interior hf hr]
  exact segment (regularity hr) (hf.level low_band) ha hb hab

theorem field_square (hf : f.Valid d) (hr : Regular f w) (hx : x ∈ Icc 0 (f.z sLow)) :
    field f w x ^ 2 ≤ (TrialFlow.trial d f w).Ni ^ 2 *
      (distance (f.z sLow) - distance x) := by
  have h := field_segment hf hr hx.1 le_rfl hx.2
  rwa [field_end hf,zero_sub,neg_sq] at h

theorem signal_square (hf : f.Valid d) (hr : Regular f w) (hs : s ∈ band) :
    TrialFlow.signal f w s ^ 2 ≤ (TrialFlow.trial d f w).Ni ^ 2 *
      (distance (f.z sLow) - distance (f.z s)) := by
  rw [← field_signal hf _ hs]
  exact field_square hf hr ⟨(hf.level hs).1,hf.z_anti low_band hs hs.1⟩

end TraceCost

end PeriodicFronts

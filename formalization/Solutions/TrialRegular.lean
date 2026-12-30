module
public import Solutions.TrialGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Regularity of the frozen pressure without an assumption on negative levels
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

structure Regular (f : Shape) (w : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (mirrorPress f w) openLevels
  bounded : ∃ C, 0 < C ∧ ∀ x ∈ levels, |B x * deriv (mirrorPress f w) x| ≤ C

theorem occurs_regular (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w)
    (t : ℝ) : Regular (G t) w := by
  obtain ⟨C,hc,he⟩ := gradient_uniform ho hl hw
  exact ⟨contDiffOn_const.mul (mirror_smooth ho hl hw t),C,hc,he t⟩

theorem outer_mem (hf : f.Valid d) (hx : x ∈ Ico (f.z sLow) 1) : x ∈ levels :=
  ⟨(hf.level low_band).1.trans hx.1,hx.2⟩

theorem outer_pos (hn : Near d) (hf : f.Valid d) (hx : x ∈ Ico (f.z sLow) 1) :
    x ∈ Ioo (0:ℝ) 1 :=
  ⟨(Ceiling.crossing_interior hn hf low_band).1.trans_le hx.1,hx.2⟩

theorem mirror_grad (f : Shape) (w : ℝ → ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv (mirrorPress f w) x = deriv (press f w) x :=
  ((mirror_eqOn f w).mono Ioo_subset_Ico_self).deriv isOpen_Ioo hx

theorem bounded_int {F : ℝ → ℝ} (hc : ContinuousOn F (Ico a b))
    (hb : ∀ x ∈ Ico a b, |F x| ≤ C) : IntegrableOn F (Ico a b) := by
  refine (integrableOn_const (C := C) measure_Ico_lt_top.ne).mono'
    (hc.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx

namespace Regular
variable (hr : Regular f w)
include hr

theorem smooth_grad : ContinuousOn (deriv (mirrorPress f w)) levels :=
  (hr.smooth.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).continuousOn.mono
    (fun _ hx => levels_open hx)

theorem grad_cont : ContinuousOn (deriv (press f w)) (Ioo (0:ℝ) 1) :=
  (hr.smooth_grad.mono Ioo_subset_Ico_self).congr (fun _ hx => (mirror_grad _ _ hx).symm)

theorem grad_out (hn : Near d) (hf : f.Valid d) :
    ContinuousOn (deriv (press f w)) (Ico (f.z sLow) 1) :=
  hr.grad_cont.mono (fun _ hx => outer_pos hn hf hx)

theorem grad_bound (hn : Near d) (hf : f.Valid d) :
    ∃ C, 0 < C ∧ ∀ x ∈ Ico (f.z sLow) 1, (1-x)*|deriv (press f w) x| ≤ C := by
  obtain ⟨C,hc,h⟩ := hr.bounded
  refine ⟨C,hc,fun x hx => ?_⟩
  have hy := outer_mem hf hx
  have he := h _ hy
  rw [mirror_grad _ _ (outer_pos hn hf hx),abs_mul,abs_of_pos (B_pos (levels_open hy))] at he
  exact (mul_le_mul_of_nonneg_right (Green.B_lower hy) (abs_nonneg _)).trans he

theorem diff (hx : x ∈ levels) : DifferentiableWithinAt ℝ (press f w) levels x :=
  ((hr.smooth.differentiableOn (by simp)).mono (s := levels)
    (fun _ hy => levels_open hy) x hx).congr (fun _ hy => (mirror_eqOn _ _ hy).symm)
      (mirror_eqOn _ _ hx).symm

theorem inside_int (hf : f.Valid d) (hw : Speed w) :
    IntegrableOn (trial d f w).inside (Ico 0 (f.z sLow)) := by
  have hc : ContinuousOn (fun x => B x * deriv (mirrorPress f w) x ^ 2 +
      (trial d f w).deviation x ^ 2) levels :=
    (B_cont.continuousOn.mul (hr.smooth_grad.pow 2)).add
      (((press_cont hf hw).sub continuousOn_const).pow 2)
  have hi := ((hc.mono (short_closed (hf.level low_band))).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integrableOn_Ico_iff_integrableOn_Ioo]
  apply hi.congr_fun _ measurableSet_Ioo
  intro x hx
  dsimp only
  rw [mirror_grad f w ⟨hx.1,hx.2.trans (hf.level low_band).2⟩]
  rfl

end Regular

end TrialFlow

end PeriodicFronts

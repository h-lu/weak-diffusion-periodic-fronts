module
public import Solutions.GaugeGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity at the seams and left time derivatives everywhere
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


def rate (f : ℝ → ℝ) (t : ℝ) := derivWithin f (Iic t) t

theorem previous (h : Reference H₀ W k K ε η) (t : ℝ) :
    ∃ j, t ∈ Ioc (H₀.P.hit j) (H₀.P.hit (j+1)) := by
  obtain ⟨j,hj⟩ := h.fst.contains t
  rcases hj.1.eq_or_lt with he|he
  · refine ⟨j-1,?_⟩
    rw [← he,sub_add_cancel]
    exact ⟨h.fst.inc (by omega),le_rfl⟩
  exact ⟨j,he,hj.2.le⟩

theorem left_on (hh : EqOn f g (Icc a b)) (ht : t ∈ Ioc a b)
    (hg : DifferentiableAt ℝ g t) : HasDerivWithinAt f (deriv g t) (Iic t) t := by
  refine hg.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic
  filter_upwards [Icc_mem_nhdsLE_of_mem ht] with u hu using hh hu

namespace Track
variable (h : Track H₀ W k K ε η s P f)
include h

theorem smooth_rise (ht : t ∈ land H₀ j) :
    ContDiffAt ℝ ∞ (riseTime P (neutral H₀ ε) H₀.P.z (H₀.left j) (H₀.a j)) t := by
  have hj := h.law s
  have hc : ContDiff ℝ ∞ ((H₀.left j).phase (H₀.a j)) :=
    Twin.Coupling.phase_smooth (h.frame₁ j)
      (h.fst.alt.2.1.1.electric_smooth h.visc h.relax) h.relax (side j) (H₀.a j)
  have hi (u v : ℝ) : ContDiff ℝ ∞ (interpolate (H₀.left j) (H₀.a j) u v) :=
    ((contDiff_const.sub hc).mul contDiff_const).add (hc.mul contDiff_const)
  exact ((hi _ _).sub (h.raw.read_smooth h.toReference)).contDiffAt.div
    (hj.read_smooth h.toReference).contDiffAt (read_ne h.toReference ht)

theorem smooth_field (ht : t ∈ post H₀ j) :
    ContDiffAt ℝ ∞ (fieldTime P (neutral H₀ ε)) t :=
  h.raw.field.neg.contDiffAt.div (h.law s).field.contDiffAt (field_ne h.toReference ht)

theorem continuous : Continuous f := by
  apply h.fst.glue_cont
  intro j
  have ht := time h.toReference j
  have ha : ContinuousOn f (land H₀ j) := ContinuousOn.congr
    (fun _ hu => (h.smooth_rise hu).continuousAt.continuousWithinAt) (h.early j)
  have hb : ContinuousOn f (post H₀ j) := ContinuousOn.congr
    (fun _ hu => (h.smooth_field hu).continuousAt.continuousWithinAt) (h.late j)
  rw [Twin.Series.legSet,← Icc_union_Icc_eq_Icc ht.1.le ht.2.le]
  exact ha.union_of_isClosed hb isClosed_Icc isClosed_Icc

theorem deriv_left (t : ℝ) : HasDerivWithinAt f (rate f t) (Iic t) t := by
  obtain ⟨j,hj⟩ := previous h.toReference t
  have hh : DifferentiableWithinAt ℝ f (Iic t) t := by
    rcases le_or_gt t (H₀.a j) with ht|ht
    · exact (left_on (h.early j) ⟨hj.1,ht⟩
        ((h.smooth_rise (j := j) ⟨hj.1.le,ht⟩).differentiableAt (by simp))).differentiableWithinAt
    exact (left_on (h.late j) ⟨ht,hj.2⟩
      ((h.smooth_field (j := j) ⟨ht.le,hj.2⟩).differentiableAt (by simp))).differentiableWithinAt
  exact hh.hasDerivWithinAt

theorem smooth (ht : H₀.regular t) : ContDiffAt ℝ ∞ f t := by
  obtain ⟨j,hj,hn⟩ := ht
  rcases lt_or_gt_of_ne hn with hl|hl
  · have hi : t ∈ Ioo (H₀.P.hit j) (H₀.a j) := ⟨hj.1,hl⟩
    exact (h.smooth_rise (j := j) (Ioo_subset_Icc_self hi)).congr_of_eventuallyEq
      ((h.early j).eventuallyEq_of_mem (Icc_mem_nhds hi.1 hi.2))
  have hi : t ∈ Ioo (H₀.a j) (H₀.P.hit (j+1)) := ⟨hl,hj.2⟩
  exact (h.smooth_field (j := j) (Ioo_subset_Icc_self hi)).congr_of_eventuallyEq
    ((h.late j).eventuallyEq_of_mem (Icc_mem_nhds hi.1 hi.2))

end Track


end Gauge

end PastFlow

end Attract

end PeriodicFronts

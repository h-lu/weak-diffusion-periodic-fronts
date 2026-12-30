module
public import Solutions.ResponseDenominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite scalar tests for the first pressure integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure Panel (H X C p q m v M : ℝ) : Prop where
  p_nonneg : 0 ≤ p
  q_nonneg : 0 ≤ q
  interval : M ∈ Ioc (0:ℝ) 1
  data : ∃ a b, Tests p q a b (1-M) ∧ Fits H X C a m ∧ Fits H X C (a+b*M) (m+v*M)

theorem Panel.allows (h : Panel H X C p q m v M) (hy : y^2 ≤ M) :
    Allows H X C (ShareBound.average (p*B y) (q*B y)) (m+v*y^2) := by
  obtain ⟨a,b,ht,h₁,h₂⟩ := h.data
  have hi : 1-M ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr h.interval.2,sub_lt_self _ h.interval.1⟩
  have hx : B y ∈ Icc (1-M) 1 := ⟨sub_le_sub_left hy _,sub_le_self _ (sq_nonneg _)⟩
  refine line h₁ h₂ h.interval.1 ⟨sq_nonneg _,hy⟩ rfl ?_
  exact (ht.upper h.p_nonneg h.q_nonneg hi hx).trans_eq (by unfold B; ring)

variable {D : MeanTrace.Weight}

theorem Panel.rows (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
    (ht : Panel H X C p q (D.a-D.b) (3*D.b) M) (hz : (f.z sLow)^2 ≤ M)
    (hl : p ≤ TrialFlow.project d f w * reach f)
    (hr : ∀ y ∈ Ico 0 (f.z sLow), q ≤ press f w y * reach f) :
    MeanTrace.Rows d f w D D 0 :=
  h.rows hf hw ht.p_nonneg ht.q_nonneg hl hr
    (fun y hy => ht.allows ((pow_le_pow_left₀ hy.1 hy.2.le 2).trans hz))

theorem Panel.point (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
    (ht : Panel H X C p p m v M) (hy : y ∈ levels) (he : y^2 ≤ M)
    (hl : 0 < l) (hr : p ≤ l * reach f) :
    |(TrialFlow.trial d f w).response l y| ≤ (m+v*y^2) * (TrialFlow.trial d f w).Ni :=
  h.at_level hf hw hy hl ht.p_nonneg hr (ht.allows he)

end ResponseChord

end PeriodicFronts

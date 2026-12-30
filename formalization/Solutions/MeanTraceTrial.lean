module
public import Solutions.MeanTraceJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The first two contributions with explicit allowance for interior mass mismatch
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open TrialFlow TraceCost CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

variable {D E : Weight} {F : ℝ → ℝ}

/-- The two response majorants can be chosen independently. -/
def Rows (d : ℝ) (f : Shape) (w : ℝ → ℝ) (D E : Weight) (k : ℝ) :=
  ∀ y ∈ Ico 0 (f.z sLow), firstRow d f w y ≤
    (signedCost (D.eval y) (E.eval y) (press f w y - TrialFlow.project d f w) +
      k * JointMass.traffic f w (TrialFlow.project d f w) y) * (TrialFlow.trial d f w).Ni

def Edge (d : ℝ) (f : Shape) (w : ℝ → ℝ) (D E : Weight) (u : ℝ) :=
  (TrialFlow.trial d f w).second ≤
    (signedCost D.edge E.edge (press f w (f.z sLow) - TrialFlow.project d f w) +
      u * JointMass.increment d f w) * (TrialFlow.trial d f w).Ni

variable (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hw hr

theorem actual (hC : 0 ≤ C) (hD : D.Fits (f.z sLow) C) (hE : E.Fits (f.z sLow) C)
    (hi : IntegrableOn F (Ico 0 (f.z sLow)))
    (hF : ∀ y ∈ Ico 0 (f.z sLow), F y ≤
      signedCost (D.eval y) (E.eval y) (press f w y - TrialFlow.project d f w) *
      (TrialFlow.trial d f w).Ni)
    (hm : m ≤ signedCost D.edge E.edge (press f w (f.z sLow) - TrialFlow.project d f w) *
      (TrialFlow.trial d f w).Ni) :
    (∫ y in Ico 0 (f.z sLow), F y) + m ≤ C * (TrialFlow.trial d f w).Ni^2 := by
  obtain ⟨x,hx,he⟩ := (project_spec hf hw).1
  have hz := hf.level low_band
  have hx' : TraceCost.field f w x = TrialFlow.project d f w - press f w (f.z sLow) := by
    rw [field_eq _ _ (shorter hz hx),dev,he]
  refine joined (regularity hr) hz (field_end hf w) hx (Ni_nonneg _ _ _) hC
    (interior hf hr).le hD hE hi ?_ ?_
  · intro y hy
    rw [hx',field_eq _ _ (shorter hz (Ico_subset_Icc_self hy)),dev,sub_sub_sub_cancel_right]
    exact hF y hy
  rwa [hx',neg_sub]

theorem joint_bound (hC : 0 ≤ C) (hD : D.Fits (f.z sLow) C) (hE : E.Fits (f.z sLow) C)
    (hF : Rows d f w D E k) (hm : Edge d f w D E u) :
    let b := TrialFlow.trial d f w
    b.first+b.second ≤ C*b.Ni^2 +
      (k*(∫ y in Ico 0 (f.z sLow), JointMass.traffic f w (TrialFlow.project d f w) y) +
        u*JointMass.increment d f w)*b.Ni := by
  let b := TrialFlow.trial d f w
  let L := JointMass.traffic f w (TrialFlow.project d f w)
  have h₁ : IntegrableOn (firstRow d f w) (Ico 0 (f.z sLow)) := first_int hf hw
  have h₂ : IntegrableOn L (Ico 0 (f.z sLow)) :=
    JointMass.traffic_int hf hw (project_pos hf hw) (hf.level low_band)
  have hh := actual (m := b.second - u*JointMass.increment d f w*b.Ni) hf hw hr hC hD hE
    (h₁.sub ((h₂.const_mul k).mul_const b.Ni)) (fun y hy => by
      change firstRow d f w y - k*L y*b.Ni ≤ _
      dsimp only [L,b]
      linarith only [hF y hy]) (by unfold Edge at hm; dsimp only [b]; linarith only [hm])
  simp only [Pi.sub_apply] at hh
  rw [integral_sub h₁ ((h₂.const_mul k).mul_const b.Ni),integral_mul_const,integral_const_mul] at hh
  change b.first - k*(∫ y in Ico 0 (f.z sLow), L y)*b.Ni +
      (b.second - u*JointMass.increment d f w*b.Ni) ≤ C*b.Ni^2 at hh
  dsimp only [L,b] at hh ⊢
  linarith only [hh]

end MeanTrace

end PeriodicFronts

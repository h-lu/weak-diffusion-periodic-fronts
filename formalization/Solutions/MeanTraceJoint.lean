module
public import Solutions.MeanTraceExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Using a single interpolation parameter for the integral and the edge
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

variable {D E : Weight} {F : ℝ → ℝ}

theorem joined (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0) (hx : x ∈ Icc 0 z)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hs : cost U z ≤ T^2)
    (hD : D.Fits z C) (hE : E.Fits z C) (hi : IntegrableOn F (Ico 0 z))
    (hF : ∀ y ∈ Ico 0 z, F y ≤ signedCost (D.eval y) (E.eval y) (U y-U x)*T)
    (hm : m ≤ signedCost D.edge E.edge (-U x)*T) :
    (∫ t in Ico 0 z, F t) + m ≤ C*T^2 := by
  obtain ⟨l,hl,r,hr,t,ht,hh,h⟩ := extrema hu hz hx
  have i₁ := (D.row_int hu hz l).const_mul t
  have i₂ := (E.row_int hu hz r).const_mul (1-t)
  have hb (y : ℝ) (hy : y ∈ Ico 0 z) :
      F y ≤ (t*D.row U l y - (1-t)*E.row U r y)*T := by
    obtain ⟨hv,hw⟩ := h y (Ico_subset_Icc_self hy)
    exact (hF y hy).trans (mul_le_mul_of_nonneg_right
      (convex_cost (D.pos y) (E.pos y) ht hh hv hw) hT)
  have hi' := setIntegral_mono_on hi ((i₁.sub i₂).mul_const T) measurableSet_Ico hb
  simp only [Pi.sub_apply] at hi'
  rw [integral_mul_const,integral_sub i₁ i₂,integral_const_mul,integral_const_mul] at hi'
  obtain ⟨hv,hw⟩ := h z (right_mem_Icc.mpr hz.1)
  have hj := convex_cost D.exterior E.exterior ht hh hv hw
  rw [he,zero_sub,zero_sub,zero_sub] at hj
  have h₁ := (abs_le.mp (D.row_bound hu hz he hl hT hC hs hD)).2
  have h₂ := (abs_le.mp (E.row_bound hu hz he hr hT hC hs hE)).1
  linarith only [hi',hm.trans (mul_le_mul_of_nonneg_right hj hT),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht.1 hT),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sub_nonneg.mpr ht.2) hT)]

end MeanTrace

end PeriodicFronts

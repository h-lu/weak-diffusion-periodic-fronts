module
public import Solutions.TrialCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The boundary term with the prescribed coefficient on each realized trial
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem edge_point (hx : x ∈ Ico (f.z sLow) 1) (a : ℝ) :
    2*a*edgeTerm (trial d f w) x ≤ a^2*(trial d f w).outside x +
      price d (f.z sLow) x*(trial d f w).No^2 :=
  edge_young hx (hf.level low_band) (rim_mem hn hf hw (outer_mem hf hx))
    (price_bound hn (hf.level low_band) hx (outside_trace hn hf hw hr hx)) a _

theorem edge_integral (a : ℝ) :
    2*a*(trial d f w).boundary ≤
      (a^2+(trial d f w).Eo^2)*(trial d f w).No^2 := by
  have hi := (outside_int hn hf hw hr).const_mul (a^2)
  have hj := (price_int d (f.z sLow)).mul_const ((trial d f w).No^2)
  have he := setIntegral_mono_on ((edge_int hn hf hw hr).const_mul (2*a))
    (hi.add hj) measurableSet_Ico (fun _ hx => edge_point hn hf hw hr hx a)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_mul_const,
    price_integral hn (hf.level low_band),← outside_square hn hf hw,← Eo_eq d f w,
    ← add_mul] at he
  exact he

omit hn hf hw hr in
theorem symmetric_cost (he : 0 < a) (h : ∀ l : ℝ, 2*l*u ≤ (l^2+a^2)*v) :
    |u| ≤ a*v := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ he
    linarith only [h (-a)]
  apply le_of_mul_le_mul_left _ he
  linarith only [h a]

theorem boundary_le :
    |(trial d f w).boundary| ≤ (trial d f w).Eo*(trial d f w).No^2 :=
  symmetric_cost ((Eo_eq d f w).symm ▸ edgeCost_pos hn (hf.level low_band))
    (edge_integral hn hf hw hr)

theorem boundary_estimates :
    0 ≤ (trial d f w).Eo ∧ (trial d f w).Eo ≤ 1 / sqrt 2 ∧
      |(trial d f w).boundary| ≤ (trial d f w).Eo*(trial d f w).No^2 := by
  refine ⟨?_,?_,boundary_le hn hf hw hr⟩
  · rw [Eo_eq]
    exact (edgeCost_pos hn (hf.level low_band)).le
  rw [Eo_eq]
  exact edgeCost_upper hn (hf.level low_band)

omit hf hr in
theorem realized_boundary (ho : Occurs d G) (t : ℝ) :
    let b := along d G w t
    0 ≤ b.H ∧ (b.H = 0 ↔ ∀ y ∈ levels, b.h y = b.c) ∧
      0 ≤ b.Eo ∧ b.Eo ≤ 1 / Real.sqrt 2 ∧ |b.boundary| ≤ b.Eo * b.No ^ 2 :=
  ⟨H_nonneg hn (ho.1 _) hw,H_zero hn (ho.1 _) hw,
    boundary_estimates hn (ho.1 _) hw (occurs_regular ho hn.low hw (rescaled t))⟩

end TrialFlow

end PeriodicFronts

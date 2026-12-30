module
public import Solutions.CutExpense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The fourth response against the exterior norm, including a vanishing norm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem No_nonneg (d : ℝ) (f : Shape) (w : ℝ → ℝ) :
    0 ≤ (TrialFlow.trial d f w).No := sqrt_nonneg _

theorem tailNorm_nonneg (d : ℝ) (f : Shape) (w : ℝ → ℝ) :
    0 ≤ tailNorm d f w := sqrt_nonneg _

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem fourth_pair {P : ℝ → ℝ} (hi : IntegrableOn P (Ico (f.z sLow) 1))
    (hr : Regular f w)
    (h : ∀ y ∈ Ico (f.z sLow) 1, (diffPrim d f w y)^2 ≤
      P y * (rim d f w y * B y) * c^2) (l : ℝ) :
    2*l*(TrialFlow.trial d f w).fourth ≤
      l^2*(TrialFlow.trial d f w).No^2 + (∫ y in Ico (f.z sLow) 1, P y)*c^2 := by
  let b := TrialFlow.trial d f w
  have h₁ := (outside_int hn hf hw hr).const_mul (l^2)
  have h₂ := hi.mul_const (c^2)
  have hp : ∀ y ∈ Ico (f.z sLow) 1,
      2*l*(diffPrim d f w y * deriv (press f w) y) ≤ l^2 * b.outside y + P y*c^2 := by
    intro y hy
    let a := rim d f w y * B y
    have ha : 0 < a := rim_pos hn hf hw hy
    change _ ≤ l^2*(a * deriv (press f w) y ^ 2) + P y*c^2
    apply le_of_mul_le_mul_left _ ha
    have hh : diffPrim d f w y ^ 2 ≤ P y * a * c ^ 2 := h y hy
    linarith only [hh,sq_nonneg (l*a*deriv (press f w) y-diffPrim d f w y)]
  have he := setIntegral_mono_on ((fourth_int hn hf hw hr).const_mul (2*l))
    (h₁.add h₂) measurableSet_Ico (fun y hy => hp y hy)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_mul_const,
    ← outside_square hn hf hw] at he
  exact he

theorem fourth_abs (hr : Regular f w) :
    |(TrialFlow.trial d f w).fourth| ≤ ceiling f * tailNorm d f w *
      (TrialFlow.trial d f w).Ni * (TrialFlow.trial d f w).No := by
  let c := ceiling f * (TrialFlow.trial d f w).Ni
  have hc : 0 ≤ c := mul_nonneg (ceiling_nonneg f) (Ni_nonneg d f w)
  have hb (y : ℝ) (hy : y ∈ Ico (f.z sLow) 1) :
      (diffPrim d f w y)^2 ≤ expense d f w y * (rim d f w y * B y) * c^2 := by
    have hx := Ico_subset_Icc_self hy
    have hp := press_pos hf hw (outer_mem hf hy)
    have hu : |diffPrim d f w y| ≤ envelope d f w y * c :=
      (change_bound hn hf hw hr hp hx).trans
        (mul_le_mul_of_nonneg_right (change_cost hn hf hw hp hx) hc)
    rw [expense,div_mul_cancel₀ _ (rim_pos hn hf hw hy).ne',← mul_pow,← sq_abs (diffPrim _ _ _ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have he := completing (sq_nonneg _) (fourth_pair hn hf hw (expense_int hn hf hw) hr hb)
  rw [← norm_square hn hf hw] at he
  have hn' := tailNorm_nonneg d f w
  have ho := No_nonneg d f w
  have hh := Ni_nonneg d f w
  have ht := ceiling_nonneg f
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]
  unfold c at he
  exact he.trans_eq (by ring)

end CutCost

end PeriodicFronts

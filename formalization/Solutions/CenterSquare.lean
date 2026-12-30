module
public import Solutions.CenterCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A necessary scalar inequality using the combined exterior square
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem charge_point (p l : ℝ) (hx : x ∈ Ico (f.z sLow) 1) :
    2*l*(outer d f w p x * deriv (press f w) x) ≤
      l^2*(TrialFlow.trial d f w).outside x + charge d f w p x := by
  have hc := CutCost.rim_pos hn hf hw hx
  let a := rim d f w x * B x
  change _ ≤ l^2*(a*deriv (press f w) x^2) + outer d f w p x^2/a
  have ha : 0 < a := hc
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add,mul_div_cancel₀ _ ha.ne']
  linarith only [sq_nonneg (l*a*deriv (press f w) x-outer d f w p x)]

theorem charge_pair (hr : Regular f w) (p l : ℝ) :
    2*l*(∫ x in Ico (f.z sLow) 1, outer d f w p x * deriv (press f w) x) ≤
      l^2*(TrialFlow.trial d f w).No^2 + chargeSum d f w p := by
  have hi := (outside_int hn hf hw hr).const_mul (l^2)
  have hj := charge_int hn hf hw p
  have he := setIntegral_mono_on ((outer_int hn hf hw hr p).const_mul (2*l))
    (hi.add hj) measurableSet_Ico (fun _ hx => charge_point hn hf hw p l hx)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,← outside_square hn hf hw] at he
  exact he

def score (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  2*(∫ x in Ico 0 (f.z sLow), inner d f w p x) + chargeSum d f w p / (1-TrialFlow.edgeCost d (f.z sLow))

omit hw in
theorem outside_pos : 0 < 1-TrialFlow.edgeCost d (f.z sLow) :=
  lt_of_lt_of_le (by norm_num) (Dissipation.outside_gap (edgeCost_upper hn (hf.level low_band)))

omit hn hf hw in
theorem peak_score (hp : Recur.Peak d w G) :
    ∃ p ∈ uIcc (center d (G 0) w) (base (G 0) w), 0 < p ∧
      (TrialFlow.trial d (G 0) w).Ni^2 ≤ score d (G 0) w p := by
  have hf := hp.occurs.1 0
  have hr := occurs_regular hp.occurs hp.near.low hp.speed 0
  obtain ⟨p,hp',h₀,he⟩ := combined hp.near hf hp.speed hr
  refine ⟨p,hp',h₀,?_⟩
  have h := hp.threshold
  dsimp only at h
  rw [he,Eo_eq] at h
  have hc := outside_pos hp.near hf
  rw [score,← sub_le_iff_le_add',le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_right h hc.le,
    charge_pair hp.near hf hp.speed hr p (1-TrialFlow.edgeCost d ((G 0).z sLow))]

end CenterLaw

end PeriodicFronts

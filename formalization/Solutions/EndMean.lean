module
public import Solutions.EndHardy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Average absolute value of the exterior pressure transform
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem mean_square {U : ℝ → ℝ} (hz : z ≤ 1)
    (hu : IntegrableOn U (Ico z 1)) (hv : IntegrableOn (fun x => U x^2) (Ico z 1)) :
    (∫ x in Ico z 1, |U x|)^2 ≤ (1-z) * ∫ x in Ico z 1, U x^2 := by
  apply TraceCost.completing (sub_nonneg.mpr hz)
  intro l
  have hi : IntegrableOn (fun _ => l^2) (Ico z 1) := integrableOn_const measure_Ico_lt_top.ne
  have he := setIntegral_mono_on (hu.abs.const_mul (2*l)) (hi.add hv) measurableSet_Ico
    (fun x _ => by
      simp only [Pi.add_apply]
      linarith only [sq_nonneg (l-|U x|),sq_abs (U x)])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hi hv,setIntegral_const,
    Real.volume_real_Ico_of_le hz,smul_eq_mul,mul_comm (1-z)] at he
  exact he

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem mean_bound (hg : gap d ≤ 1/2) (hp : 0 < p) (hs : 1-f.z sLow ≤ 4*p*gap d) :
    (∫ x in Ico (f.z sLow) 1, |offset f w p x|) ≤
      36*p*gap d * (TrialFlow.trial d f w).No := by
  have ho := CutCost.No_nonneg d f w
  have hd := hn.1
  have hz := (hf.level low_band).2.le
  refine le_of_sq_le_sq ?_ (by positivity)
  apply (mean_square hz (offset_int hf hw hp) (offset_sq_int hf hw hp)).trans
  have he := hardy hn hf hw hr hg hp hs
  apply (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz)).trans
  apply (mul_le_mul_of_nonneg_right hs (by positivity)).trans
  linarith only [sq_nonneg (p*gap d*(TrialFlow.trial d f w).No)]

theorem total_cost (hg : gap d ≤ 1/2) (hp : 0 < p) (hs : 1-f.z sLow ≤ 4*p*gap d) :
    let b := TrialFlow.trial d f w
    2 * (∫ x in Ico (f.z sLow) 1, cost (offset f w p x)) ≤
      p * gap d * (288*b.No + 51200*b.No^2) := by
  dsimp only
  rw [cost_value hf hw hp]
  linarith only [mean_bound hn hf hw hr hg hp hs,hardy hn hf hw hr hg hp hs]

end EndGap

end PeriodicFronts

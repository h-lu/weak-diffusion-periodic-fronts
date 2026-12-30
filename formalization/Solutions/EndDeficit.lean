module
public import Solutions.EndWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed exterior mass deficit controls the pressure mismatch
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

theorem scaled_mass_anti (hf : f.Valid d) (hw : Speed w) (hz : z ∈ levels)
    (hp : 0 < p) (hpq : p ≤ q) :
    q * mass f w q (1-z) ≤ p * mass f w p (1-z) := by
  have hi : Ico z 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hu := ((weight_int hf hw (hp.trans_le hpq)).mono_set hi).const_mul q
  have hv := ((weight_int hf hw hp).mono_set hi).const_mul p
  have he := setIntegral_mono_on hu hv measurableSet_Ico (fun y hy => by
    have ha := mul_le_mul_of_nonneg_left (CutCost.scaled_anti hf hw (hi hy) hp hpq)
      (sub_nonneg.mpr hy.2.le)
    linarith only [ha])
  rw [integral_const_mul,integral_const_mul] at he
  rw [mass_level _ _ _ (levels_open hz),mass_level _ _ _ (levels_open hz)]
  linarith only [he]

def orientation (p c : ℝ) : ℝ := if c < p then 1 else -1

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem deficit_above (hp : center d f w < project d f w) :
    project d f w * mass f w (project d f w) (1-f.z sLow) ≤ center d f w * gap d := by
  have hc := center_pos hn hf hw
  have hz := hf.level low_band
  have hy := pivot_mem hn hf hw
  have he := (mass_inc hf hw hc).monotoneOn (Ioo_subset_Ico_self (strip_of_level hz))
    (Ioo_subset_Ico_self (strip_of_level hy))
    (sub_le_sub_left (order_above hn hf hw hp).1 _)
  rw [pivot_mass hn hf hw] at he
  exact (scaled_mass_anti hf hw hz hc hp.le).trans (mul_le_mul_of_nonneg_left he hc.le)

theorem deficit_below (hp : project d f w < center d f w) :
    center d f w * gap d ≤ project d f w * mass f w (project d f w) (1-f.z sLow) := by
  have hc := center_pos hn hf hw
  have hz := hf.level low_band
  have hy := pivot_mem hn hf hw
  have he := (mass_inc hf hw hc).monotoneOn (Ioo_subset_Ico_self (strip_of_level hy))
    (Ioo_subset_Ico_self (strip_of_level hz))
    (sub_le_sub_left (order_below hn hf hw hp).1 _)
  rw [pivot_mass hn hf hw] at he
  exact (mul_le_mul_of_nonneg_left he hc.le).trans
    (scaled_mass_anti hf hw hz (project_pos hf hw) hp.le)

theorem deficit (hne : project d f w ≠ center d f w) :
    let P := project d f w
    let a := center d f w
    gap d * |P-a| ≤ P * (orientation P a * (gap d - mass f w P (1-f.z sLow))) := by
  dsimp only
  rcases lt_or_gt_of_ne hne with hp|hp
  · rw [orientation,ite_eq_right hp.not_gt,abs_of_neg (sub_neg.mpr hp)]
    linarith only [deficit_below hn hf hw hp]
  rw [orientation,ite_eq_left hp,abs_of_pos (sub_pos.mpr hp)]
  linarith only [deficit_above hn hf hw hp]

end EndGap

end PeriodicFronts

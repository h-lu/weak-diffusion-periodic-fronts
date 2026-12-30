module
public import Solutions.EndGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coupling interior content to exterior mass across the two crossings
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem content_price (hp : 0 < p) (hpq : p ≤ q) (hz : z ∈ levels) :
    q * content f w q z ≤ p * content f w p z := by
  rw [content_pos_side _ _ _ hz.1,content_pos_side _ _ _ hz.1,← integral_const_mul,
    ← integral_const_mul]
  exact setIntegral_mono_on ((vel_int hf hw (hp.trans_le hpq) hz).const_mul _)
    ((vel_int hf hw hp hz).const_mul _) measurableSet_Ico
    (fun _ hx => CutCost.scaled_anti hf hw (short hz hx) hp hpq)

theorem shell_price (hp : 0 < p) (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    2*(1-y) * (content f w p y - content f w p x) ≤
      mass f w p (1-x) - mass f w p (1-y) := by
  have hv := vel_int hf hw hp hy
  have hu := (weight_int hf hw hp).mono_set (Ico_subset_Ico_left hx.1)
  have he := setIntegral_mono_on
    ((hv.mono_set (Ico_subset_Ico_left hx.1)).const_mul (1-y))
    (hu.mono_set (Ico_subset_Ico_right hy.2.le)) measurableSet_Ico (fun t ht =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2.le 1)
        (velocity_pos hf hw (levels_open (short hy ⟨hx.1.trans ht.1,ht.2⟩)) hp).le)
  rw [integral_const_mul] at he
  rw [content_pos_side _ _ _ hy.1,content_pos_side _ _ _ hx.1,ico_split hx.1 hxy hv,
    mass_level _ _ _ (levels_open hx),mass_level _ _ _ (levels_open hy),
    ico_split hxy hy.2.le hu]
  linarith only [he]

theorem shell_scaled (hp : 0 < p) (hpq : p ≤ q)
    (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    2*(1-y) * (q * content f w q y - p * content f w p x) ≤
      p * mass f w p (1-x) - q * mass f w q (1-y) := by
  have ha := mul_le_mul_of_nonneg_left (content_price hf hw hp hpq hy)
    (mul_nonneg two_pos.le (sub_nonneg.mpr hy.2.le))
  have hb := mul_le_mul_of_nonneg_left (shell_price hf hw hp hx hy hxy) hp.le
  linarith only [ha,hb,scaled_mass_anti hf hw hy hp hpq]

end JointMass

end PeriodicFronts

module
public import Solutions.MassDistanceOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A two-sided comparison for the implicit center pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem center_lower (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1)
    (he : p*gap d ≤ p*mass f w p r)
    (hi : p*scaledMass d + defect f w p (1-r) ≤ distance (1-r)) :
    p ≤ center d f w := by
  have ha := le_of_mul_le_mul_left he hp
  have hb : scaledMass d ≤ content f w p (1-r) := by
    apply le_of_mul_le_mul_left _ hp
    rw [defect] at hi
    linarith only [hi]
  have hz : lengthAt f w p (gap d) ≤ r := by
    apply ((mass_inc hf hw hp).le_iff_le
      (length_mem hf hw hp hn.1) (short_strip (Ioc_subset_Icc_self hr))).mp
    rw [(solve_mass hf hw hp hn.1).2]
    exact ha
  apply ((amount_anti hf hw hn.1).le_iff_ge (center_pos hn hf hw) hp).mp
  rw [(center_spec hn hf hw).2]
  exact hb.trans ((content_inc hf hw hp).monotoneOn (levels_open (short_level hr))
    (cross_mem hf hw hn.1 hp) (sub_le_sub_left hz 1))

theorem center_upper (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1)
    (he : p*mass f w p r ≤ p*gap d)
    (hi : distance (1-r) ≤ p*scaledMass d + defect f w p (1-r)) :
    center d f w ≤ p := by
  have ha := le_of_mul_le_mul_left he hp
  have hb : content f w p (1-r) ≤ scaledMass d := by
    apply le_of_mul_le_mul_left _ hp
    rw [defect] at hi
    linarith only [hi]
  have hz : r ≤ lengthAt f w p (gap d) := by
    apply ((mass_inc hf hw hp).le_iff_le
      (short_strip (Ioc_subset_Icc_self hr)) (length_mem hf hw hp hn.1)).mp
    rw [(solve_mass hf hw hp hn.1).2]
    exact ha
  apply ((amount_anti hf hw hn.1).le_iff_ge hp (center_pos hn hf hw)).mp
  rw [(center_spec hn hf hw).2]
  exact ((content_inc hf hw hp).monotoneOn (cross_mem hf hw hn.1 hp)
    (levels_open (short_level hr)) (sub_le_sub_left hz 1)).trans hb

end MassDistance

end PeriodicFronts

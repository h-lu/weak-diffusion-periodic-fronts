module
public import Solutions.MixEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Growth, continuity and localization of the energy comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Scales
variable (D : Scales k K)

theorem linearSize_le (ha : α ∈ Ioo (0:ℝ) 1) (hg : Slice α g) (hx : x ∈ openLevels) :
    D.linearSize g x ≤ D.factor * levelSize α g * power α x := by
  unfold linearSize factor
  linarith only [mul_le_mul_of_nonneg_left (hg.potential_growth ha hx) D.L_pos.le,
    mul_le_mul_of_nonneg_left (hg.primitive_growth ha hx) D.N_pos.le,hg.density_growth ha hx]

theorem source_le (R : Envelope α k K) (he : 0 ≤ ε) (hg : Slice α g) (hx : x ∈ levels) :
    D.linearSize g x/R.P ε x ≤ D.threshold R*levelSize α g := by
  have hi := levels_open hx
  have hs := size_nonneg hg.finite
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (D.threshold_lower R) hs)
  apply (div_le_iff₀ (R.P_pos he hi)).mpr
  refine (D.linearSize_le R.exponent hg hi).trans ?_
  have hd := R.small
  have hu := mul_le_mul_of_nonneg_left (R.P_lower he hi) (mul_nonneg D.factor_pos.le hs)
  field_simp
  linarith only [hu]

def quotient (R : Envelope α k K) (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  D.amp g x/R.P ε x

theorem quotient_le (R : Envelope α k K) (he : 0 ≤ ε) (hg : Slice α g) (hx : x ∈ levels) :
    D.quotient R ε g x ≤ D.threshold R * levelSize α g :=
  (div_le_div_of_nonneg_right (D.amp_le g x) (R.P_pos he (levels_open hx)).le).trans
    (D.source_le R he hg hx)

theorem quotient_capture (R : Envelope α k K) (F : Flow α k K l r) (he : 0 < ε) :
    Captured l r levels (fun t => D.quotient R ε (F.g t)) := by
  apply R.single_capture (C := D.factor*F.M) he
  intro t ht x hx
  have hi := levels_open hx
  exact ((D.amp_le _ _).trans (D.linearSize_le F.exponent (F.slice ht) hi)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (F.size_bound ht) D.factor_pos.le)
      (power_pos α hi).le)

theorem E_cont {S : Set ℝ} (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (Function.uncurry (fun t => D.E (G t))) (S ×ˢ openLevels) :=
  ((continuousOn_const.mul ((potential_joint hc).pow 2)).add
    (continuousOn_const.mul ((anchored_joint hc).pow 2))).add ((density_joint hc).pow 2)

theorem linearSize_cont {S : Set ℝ} (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (Function.uncurry (fun t => D.linearSize (G t))) (S ×ˢ openLevels) :=
  ((continuousOn_const.mul (potential_joint hc).abs).add
    (continuousOn_const.mul (anchored_joint hc).abs)).add (density_joint hc).abs

theorem quotient_cont (R : Envelope α k K) (F : Flow α k K l r) (he : 0 ≤ ε) :
    ContinuousOn (Function.uncurry (fun t => D.quotient R ε (F.g t))) (Icc l r ×ˢ levels) :=
  ((D.E_cont F.cont).sqrt.mono (prod_mono Subset.rfl (fun _ hx => levels_open hx))).div
    ((R.P_smooth ε).continuousOn.comp continuousOn_snd (fun _ hz => levels_open hz.2))
      fun _ hz => (R.P_pos he (levels_open hz.2)).ne'

end Scales

end Mix

end PeriodicFronts

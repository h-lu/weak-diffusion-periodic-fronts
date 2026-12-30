module
public import Solutions.MixCapture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous control of the two spatial ends and joint continuity of the ratio
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Envelope
variable (R : Envelope α k K)

theorem both_in_core (he : 0 ≤ ε) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hx : x ∈ levels) (hy : y ∈ levels)
    (hh : p*(R.P ε x+R.P ε y) ≤ C*power α x + C*power α y) :
    x ∈ R.core ε p (2*C) ∧ y ∈ R.core ε p (2*C) := by
  have same (z u : ℝ) (hz : z ∈ levels) (hu : u ∈ levels) (hb : B z ≤ B u)
      (hi : p*(R.P ε z+R.P ε u) ≤ C*power α z+C*power α u) :
      z ∈ R.core ε p (2*C) ∧ u ∈ R.core ε p (2*C) := by
    have hv := mul_le_mul_of_nonneg_left (power_level R.low.le (levels_open hz) hb) hC
    have hw : p*R.P ε z ≤ 2*C*power α z := by
      linarith only [hv,hi,mul_nonneg hp (R.P_pos he (levels_open hu)).le]
    have hm := R.in_core he hp hz hw
    exact ⟨hm,R.core_grow (by positivity) hm hu hb⟩
  rcases le_total (B x) (B y) with h|h
  · exact same x y hx hy h hh
  exact (same y x hy hx h (by linarith only [hh])).symm

theorem ratio_capture (F : Flow α k K l r) (he : 0 < ε) :
    Captured l r (levels ×ˢ levels) (fun t => R.ratio ε (F.g t)) := by
  intro p hp
  have hh := R.core_compact ε p (2*(8*F.M))
  have hi := R.core_subset he hp (2*(8*F.M))
  refine ⟨_,hh.prod hh,prod_mono hi hi,?_⟩
  rintro t ht ⟨x,y⟩ ⟨hx,hy⟩ hv
  have hu (z : ℝ) (hz : z ∈ levels) :
      |shapePotential (F.g t) z| ≤ 8*F.M*power α z :=
    ((F.slice ht).potential_growth F.exponent (levels_open hz)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (F.size_bound ht)
        (by norm_num)) (power_pos _ (levels_open hz)).le)
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) F.M_nonneg
  refine R.both_in_core he.le hp.le hc hx hy ?_
  exact ((le_div_iff₀ (R.sum_pos he.le hx hy)).mp hv).trans
    ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hu _ hx) (hu _ hy))))

theorem ratio_cont {S : Set ℝ} (he : 0 ≤ ε)
    (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (Function.uncurry (fun t => R.ratio ε (G t))) (S ×ˢ (levels ×ˢ levels)) := by
  let L := S ×ˢ (levels ×ˢ levels)
  have hu := potential_joint hc
  have hp := (R.P_smooth ε).continuousOn
  have hh : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.1) L := continuous_snd.fst.continuousOn
  have hi : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.2) L := continuous_snd.snd.continuousOn
  have hx : MapsTo (fun z : ℝ × ℝ × ℝ => z.2.1) L openLevels := fun _ hz => levels_open hz.2.1
  have hy : MapsTo (fun z : ℝ × ℝ × ℝ => z.2.2) L openLevels := fun _ hz => levels_open hz.2.2
  exact ((hu.comp (continuousOn_fst.prodMk hh) (fun _ hz => ⟨hz.1,hx hz⟩)).sub
    (hu.comp (continuousOn_fst.prodMk hi) (fun _ hz => ⟨hz.1,hy hz⟩))).div
    ((hp.comp hh hx).add (hp.comp hi hy)) (fun _ hz => (R.sum_pos he hz.2.1 hz.2.2).ne')

end Envelope

end Mix

end PeriodicFronts

module
public import Solutions.ShortShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Explicit exterior norm for a large mass parameter
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow ShellBound WidthBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem fixed_budget (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ)
    (hg : 6/5 ≤ gap d) :
    Budget d (G t) w (9/10) (3/5) 0 5 (5/6) (1/2) 0 := by
  have hf := ho.1 t
  refine ⟨by norm_num,by norm_num,le_rfl,by norm_num,by norm_num,by norm_num,le_rfl,
    cap_test hn hf hw hg,minorant hn hf hw hg,?_,?_,?_,by norm_num⟩
  · exact shrink (u := 0) (v := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact stretch le_rfl le_rfl (by norm_num)
  have hz := (hf.level low_band).1
  have hd : 478/1000 ≤ Sweep.reach (G t)-JointMass.tariff (G t) := by
    unfold JointMass.tariff
    linarith only [Sweep.reach_ge hf]
  have hl : 57/25 ≤ 2*(1+(G t).z sLow)*(18/25+9/10*(Sweep.reach (G t)-JointMass.tariff (G t))) := by
    linarith only [hd,hz,mul_le_mul_of_nonneg_left hd hz]
  intro y hy
  refine linear_excess hn hw ho t (by norm_num) (by norm_num) (by norm_num) ?_ hl ?_ hy
  · linarith only [volume_limit hn,hn.2]
  linarith only [hz]

theorem reduce_tail (hr : r ∈ Icc (0:ℝ) 1) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (h : 8*(2-r)*X ≤ ρ*(2-r/2)*
      ((2*(77/200)-1/2*(77/200)^2)*(5*ρ)+(2-0)*(5/6*ρ)) +
      2*ρ*(2-r)*r+(1+ρ)*r^2) : X ≤ 3/2 := by
  have hr' : 0 < 2-r := by linarith only [hr.2]
  have ha : ρ^2*(2-r/2) ≤ (3/2)*(2-r) := by
    refine (mul_le_of_le_one_left (by linarith only [hr.2]) (pow_le_one₀ hρ.1 hρ.2)).trans ?_
    linarith only [hr.2]
  have hb : ρ*(2-r)*r ≤ 2-r := (mul_le_of_le_one_right
    (mul_nonneg hρ.1 hr'.le) hr.2).trans (mul_le_of_le_one_left hr'.le hρ.2)
  have hc : (1+ρ)*r^2 ≤ 2 := by
    refine (mul_le_of_le_one_right (add_nonneg zero_le_one hρ.1)
      (pow_le_one₀ hr.1 hr.2)).trans ?_
    linarith only [hρ.2]
  apply le_of_mul_le_mul_left _ hr'
  linarith only [h,ha,hb,hc,hr.2]

theorem tail (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ)
    (hg : 6/5 ≤ gap d) : CutCost.tailNorm d (G t) w ≤ 49/40 := by
  have hz := (ho.1 t).level low_band
  have he := Budget.capped hn (ho.1 t) hw (fixed_budget hn hw ho t hg)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hi := reduce_tail ⟨sub_nonneg.mpr hz.2.le,sub_le_self _ hz.1⟩ (EndGap.cap_mem hn) he
  exact le_of_sq_le_sq (by linarith only [hi]) (by norm_num)

end ShortCrossing

end PeriodicFronts

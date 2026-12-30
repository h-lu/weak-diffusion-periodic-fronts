module
public import Solutions.LongJump
public import Solutions.WidthPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The small outer and boundary terms in the candidate inequality
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem Region.second (h : Region d f w) :
    2*(TrialFlow.trial d f w).second ≤ 1/1000*(TrialFlow.trial d f w).Ni^2 := by
  obtain ⟨x,hx,he⟩ := (project_spec h.valid h.speed).1
  have ht := CutCost.second_size h.near h.valid h.speed h.regular hx he
  have hh := h.diagonal hx
  have hi := cap_exterior h.near h.valid
  have hv := (cap_spec h.near).1.1
  have hm : max (1-f.z sLow) (capLength d/2) ≤ capLength d :=
    max_le hi (by linarith only [hv])
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (ceiling_le_one f) two_pos.le)
    hh (sqrt_nonneg _) (by norm_num)
  have hu := mul_le_mul hb hm (le_trans (sub_nonneg.mpr (h.valid.level low_band).2.le)
    (le_max_left _ _)) (mul_nonneg (by norm_num) h.dist_pos.le)
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hu,h.cap]) (sq_nonneg _))

theorem tail (hp : Recur.Peak d w G) (h : Region d (G 0) w) :
    CutCost.tailNorm d (G 0) w ≤ 1/500 := by
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [WidthBound.tail_uniform hp.near hp.speed hp.occurs 0,h.tiny]

theorem cost (hp : Recur.Peak d w G) (h : Region d (G 0) w)
    (hu : 8/3 ≤ T) (hx : distance ((G 0).z sLow) = T^4) :
    let b := TrialFlow.trial d (G 0) w
    2*(b.first+b.second+b.third) ≤ 963/1000*b.Ni^2 + 2*(153/1000)*b.Ni*b.No := by
  have ht := third_bound hp h hu hx
  dsimp only at ht ⊢
  linarith only [(le_abs_self _).trans (h.first hu hx),h.second,(le_abs_self _).trans ht]

theorem exclude (hp : Recur.Peak d w G) (hu : 8/3 ≤ T)
    (hx : distance ((G 0).z sLow) = T^4) : False := by
  have h := of_peak hp (hx.symm ▸ fourth hu : 50 ≤ distance ((G 0).z sLow))
  have he := WidthBound.necessary hp (cost hp h hu hx) (tail hp h)
  have hi : (153/1000+ceiling (G 0)*(1/500))^2 ≤ (155/1000:ℝ)^2 := by
    have hh := ceiling_nonneg (G 0)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [ceiling_le_one (G 0)]) _
  linarith only [he,hi,(EdgeGain.budget_range hp.near).1]

end LongRange

end PeriodicFronts

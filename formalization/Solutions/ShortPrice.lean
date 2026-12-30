module
public import Solutions.ShortTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pressure displacement bound linear in the inverse exterior mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem amount_le (hn : Near d) (hf : f.Valid d) :
    JointMass.amount d f ≤ 932/1000+792/1000*gap d := by
  have hz := hf.level low_band
  have hh := pow_le_one₀ (sub_nonneg.mpr hz.2.le) (sub_le_self (1:ℝ) hz.1) (n := 2)
  rw [JointMass.amount]
  linarith only [mul_le_of_le_one_right (tariff_pos hf).le hh,Observation.tariff_gap hn hf,hn.1]

theorem allowance_le (hn : Near d) (hf : f.Valid d) :
    allowance d f ≤ (2+gap d)^2 := by
  let a := JointMass.amount d f
  let b := 932/1000+792/1000*gap d
  have hi : a ≤ b := amount_le hn hf
  have hl : b ≤ limit d := by unfold b limit; linarith only [hn.1]
  have hz := hf.level low_band
  have he : a^2 ≤ a^2/(1-f.z sLow) := by
    rw [le_div_iff₀ (sub_pos.mpr hz.2)]
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hz.1)
  have hh : 2*limit d*b - b^2 ≤ (2+gap d)^2 := by
    unfold limit b
    linarith only [sq_nonneg (gap d-1/2),sq_nonneg (gap d),hn.1,hn.2]
  have hu : 0 ≤ 2*limit d-b-a := by linarith only [hi,hl]
  change 2*limit d*a-a^2/(1-f.z sLow) ≤ _
  linarith only [he,hh,mul_nonneg (sub_nonneg.mpr hi) hu]

theorem jump (h : Recur.Peak d w G) (hk : 0 ≤ k) (hs : 2+gap d ≤ k*gap d) :
    |project d (G 0) w-center d (G 0) w| ≤ k*(TrialFlow.trial d (G 0) w).No := by
  have hf := h.occurs.1 0
  apply transfer h hk
  exact (allowance_le h.near hf).trans
    ((pow_le_pow_left₀ (add_nonneg two_pos.le h.near.1.le) hs 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (ratio_ge h.near (hf.level low_band))))

theorem gap_floor (hn : Near d) (hf : f.Valid d) (hz : f.z sLow ≤ 1/10) : 6/5 ≤ gap d := by
  have hu : 9/10 ≤ capLength d := by linarith only [cap_exterior hn hf,hz]
  have ht : (9/10:ℝ)^2 ≤ capLength d^2 := pow_le_pow_left₀ (by norm_num) hu 2
  have hv : (2-capLength d)^2 ≤ (11/10:ℝ)^2 := pow_le_pow_left₀
    (by linarith only [(cap_spec hn).1.2]) (by linarith only [hu]) 2
  linarith only [Observation.gap_ratio hn,
    mul_le_mul_of_nonneg_right Observation.ratio_bounds.1.le (sq_nonneg (capLength d)),
    ht,mul_le_mul_of_nonneg_left hv hn.1.le]

end ShortCrossing

end PeriodicFronts

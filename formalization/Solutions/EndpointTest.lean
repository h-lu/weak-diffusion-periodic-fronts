module
public import Solutions.EndpointCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A compact test for the weighted slope lower bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem FullProfile.V_time (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun s => stateV (Y s) y)
      (F (electric Y t) - ε * deriv (deriv (stateP (Y t))) y) t := by
  have he : stateP (Y t) =ᶠ[𝓝 y] inverseSlope (quantile d n) t :=
    Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz => h.stateP_eq _ hz
  rw [he.deriv.deriv_eq]
  exact (h.slope_time _ hy).congr_of_eventuallyEq
    (Eventually.of_forall fun s => h.stateV_eq s hy)

namespace Reference
variable {R : Reference d} {z : ℝ}

def test (R : Reference d) (p : X d) (z y : ℝ) :=
  R.coefficient*stateP p y / (1-relativeLevel R.threshold p z*stateP p y) - B y

namespace Controls
variable (hc : R.Controls K) (h : Invariant ε η K)
include hc h

theorem slope_margin (hp : p ∈ K) (hz : z ∈ R.domain) (hy : y ∈ levels) :
    R.gap ≤ stateV p y-relativeLevel R.threshold p z := by
  have he := hc.lower p hp z hz
  have hm : stateV p 0 ≤ stateV p y := by
    rw [stateV_front]
    exact (h.front hp).V_inc zero_level hy hy.1
  linarith only [he,hm]

theorem denominator (hp : p ∈ K) (hz : z ∈ R.domain) (hy : y ∈ Icc (0:ℝ) 1) :
    0 < 1-relativeLevel R.threshold p z*stateP p y := by
  rcases hy.2.eq_or_lt with he|hu
  · rw [he,stateP_zero _ (by simp [openLevels])]
    norm_num
  have h₁ : y ∈ levels := ⟨hy.1,hu⟩
  have h₂ := levels_open h₁
  rw [stateP_eq _ h₂,← mul_div_assoc,mul_one,sub_pos,div_lt_one (h.stateV_pos hp h₂)]
  linarith only [R.gap_pos,hc.slope_margin h hp hz h₁]

theorem test_slope (hp : p ∈ K) (hz : z ∈ R.domain) (hy : y ∈ levels) :
    R.test p z y = R.coefficient/(stateV p y-relativeLevel R.threshold p z)-B y := by
  have hv := h.stateV_pos hp (levels_open hy)
  have ht := R.gap_pos.trans_le (hc.slope_margin h hp hz hy)
  rw [test,stateP_eq _ (levels_open hy),← mul_div_assoc,mul_one,← mul_div_assoc,mul_one,
    one_sub_div hv.ne',div_div_div_cancel_right₀ hv.ne']

theorem test_cont :
    ContinuousOn (fun u : X d × ℝ × ℝ => R.test u.1 u.2.1 u.2.2)
      (K ×ˢ R.domain ×ˢ Icc 0 1) := by
  have hp := h.stateP_cont.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
    (s := K ×ˢ R.domain ×ˢ Icc (0:ℝ) 1) (fun _ hu => ⟨hu.1,mem_univ _⟩)
  have hr := (h.relative_cont R.threshold).comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
    (s := K ×ˢ R.domain ×ˢ Icc (0:ℝ) 1) (fun _ hu => ⟨hu.1,R.subset hu.2.1⟩)
  exact ((continuousOn_const.mul hp).div (continuousOn_const.sub (hr.mul hp))
    (fun _ hu => (hc.denominator h hu.1 hu.2.1 hu.2.2).ne')).sub
      (B_cont.comp continuous_snd.snd).continuousOn

theorem test_time (hp : CompleteIn ε η K Y) (hn : FullProfile ε Y n)
    (hz : z ∈ R.domain) (hy : y ∈ levels)
    (hm : ∀ t, R.test (Y t) z y ≤ R.test (Y 0) z y) :
    deriv (deriv (stateP (Y 0))) y = -2*pressureRatio (Y 0) z := by
  have hmt : IsLocalMin (fun t => stateV (Y t) y-relativeLevel R.threshold (Y t) z) 0 := by
    refine Eventually.of_forall fun t => ?_
    have ht := hm t
    rw [hc.test_slope h (hp.2 t).1 hz hy,hc.test_slope h (hp.2 0).1 hz hy,
      sub_le_sub_iff_right,div_le_div_iff₀
        (R.gap_pos.trans_le (hc.slope_margin h (hp.2 t).1 hz hy))
        (R.gap_pos.trans_le (hc.slope_margin h (hp.2 0).1 hz hy))] at ht
    exact le_of_mul_le_mul_left ht (R.coeff_pos hc.band.floor)
  have he := hmt.hasDerivAt_eq_zero ((hn.V_time _ (levels_open hy)).fun_sub
    (hn.relative_time hp.1 h.visc h.relax 0 _ (levels_open (R.subset hz))))
  apply mul_left_cancel₀ h.visc.ne'
  linarith only [he]

theorem test_reference (hp : p ∈ K) (hz : z ∈ R.domain) (hy : y ∈ levels)
    (hm : IsMaxOn (fun u => R.test p u y) R.domain z) :
    IsMaxOn (relativeLevel R.threshold p) R.domain z := by
  intro u hu
  have hm' : R.test p u y ≤ R.test p z y := hm hu
  rw [hc.test_slope h hp hu hy,hc.test_slope h hp hz hy,
    sub_le_sub_iff_right,div_le_div_iff₀
      (R.gap_pos.trans_le (hc.slope_margin h hp hu hy))
      (R.gap_pos.trans_le (hc.slope_margin h hp hz hy))] at hm'
  change relativeLevel R.threshold p u ≤ relativeLevel R.threshold p z
  linarith only [le_of_mul_le_mul_left hm' (R.coeff_pos hc.band.floor)]

end Controls
end Reference
end PeriodicFronts

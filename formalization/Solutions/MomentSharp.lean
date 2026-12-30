module
public import Solutions.PulseObserved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Matching lower bound for the actual supremum and every real moment order
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {U : Evolution d} {M D ρ b u k c δ H : ℝ}

/-- The amplitude factor is chosen before the input radius and the test time.
The same argument covers the endpoint u = 0. -/
theorem amplitude_factor (hu : 0 ≤ u) (hb : 0 < b) (hr : 0 < ρ) (hH : 1 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ ∈ Ioc (0:ℝ) ρ, ∀ t : ℝ, 1 ≤ t →
      let m := c*δ*(1+t)^(-u)
      m ∈ Ioc (0:ℝ) b ∧
      (1+(H*(1+t)+2+2))^u * (pulseCost*m) ≤ δ := by
  let A := (H+5)^u
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  let c := min (b/ρ) (1/(A*pulseCost))
  have hc : 0 < c := lt_min (div_pos hb hr) (div_pos one_pos (mul_pos hA pulseCost_pos))
  refine ⟨c,hc,fun δ hd t ht => ?_⟩
  have hp := hd.1
  have h₀ : 0 < 1+t := by linarith
  have h₁ : 1 ≤ (1+t)^u := Real.one_le_rpow (by linarith) hu
  have h₂ := (le_div_iff₀ hr).mp (show c ≤ b/ρ from min_le_left _ _)
  have h₃ := (le_div_iff₀ (mul_pos hA pulseCost_pos)).mp
    (show c ≤ 1/(A*pulseCost) from min_le_right _ _)
  have hv : (1+(H*(1+t)+2+2))^u ≤ A*(1+t)^u := by
    unfold A
    rw [← Real.mul_rpow (by linarith : 0 ≤ H+5) h₀.le]
    have hpos := zero_lt_one.trans hH
    exact Real.rpow_le_rpow (by positivity) (by linarith) hu
  dsimp only
  rw [Real.rpow_neg h₀.le]
  have ha := zero_lt_one.trans_le h₁
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · rw [← div_eq_mul_inv]
    exact (div_le_self (by positivity) h₁).trans
      ((mul_le_mul_of_nonneg_left hd.2 hc.le).trans h₂)
  have hq := pulseCost_pos
  calc
    _ ≤ A*(1+t)^u * (pulseCost*(c*δ*((1+t)^u)⁻¹)) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = c*(A*pulseCost)*δ := by field_simp
    _ ≤ δ := mul_le_of_le_one_left hp.le h₃

theorem Tube.sharp (h : Tube ε η U Y n M D ρ) (hu : 0 ≤ u) :
    ∃ cp : ℝ, 0 < cp ∧ MomentLower U Y ρ u cp := by
  obtain ⟨b,k,T,hb,hk,hT,he⟩ := h.pulse_uniform
  obtain ⟨c,hc,ha⟩ := amplitude_factor hu hb h.size h.reach_one
  refine ⟨k*c,mul_pos hk hc,fun δ hd => ⟨T,zero_le_one.trans hT,fun t ht => ?_⟩⟩
  have ht' := hT.trans ht
  obtain ⟨hm,hw⟩ := ha δ hd t ht'
  obtain ⟨p,hp,hh⟩ := he t ht _ hm
  have hL : 0 ≤ reach ε M*(1+t)+2 := by
    have hh₀ := zero_lt_one.trans h.reach_one
    have ht₀ := zero_lt_one.trans_le ht'
    positivity
  have hi : distH (U (base p) t) Y ∈ errorsAt U Y u δ t :=
    ⟨p,(hp.weighted_bound hL hu).trans (ENNReal.ofReal_le_ofReal hw),rfl⟩
  have hl := isLUB_csSup ⟨_,hi⟩ (h.upper_at hu hd (zero_le_one.trans ht'))
  refine ⟨_,hl,le_trans ?_ (hl.1 hi)⟩
  convert hh using 1
  ring

end Pulse
end PeriodicFronts

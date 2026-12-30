module
public import Solutions.TraceLawGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The response as a bounded functional with an explicit coefficient
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Sweep
variable {U F : ℝ → ℝ}

def response (f : Shape) (w : ℝ → ℝ) (v : ℝ) (U : ℝ → ℝ) :=
  action f w v (obs f U) / weight f w v

def core (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  min (345/1000 + 708/1000*share f w v) (554/1000*√(span f))

def dualRate (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  core f w v + share f w v / weight f w v * gapRate f

theorem gapRate_nonneg (f : Shape) : 0 ≤ gapRate f :=
  le_min (by norm_num) (by positivity)

theorem dualRate_nonneg (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) :
    0 ≤ dualRate f w v := by
  have hs := (share_bounds hf hw hv).1
  exact add_nonneg (le_min (by positivity) (by positivity))
    (mul_nonneg (div_nonneg hs (weight_pos hf hw hv).le) (gapRate_nonneg f))

theorem dualRate_le (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) :
    dualRate f w v ≤ ceiling f := by
  have hh := share_bounds hf hw hv
  have he : share f w v / weight f w v ≤ 1 :=
    (div_le_one (weight_pos hf hw hv)).mpr (hh.2.trans (weight_lower hf hw hv).le)
  have hi := mul_le_of_le_one_left (gapRate_nonneg f) he
  unfold dualRate core
  refine le_min ?_ (add_le_add (min_le_right _ _) hi)
  have hj : gapRate f ≤ 8/100 := min_le_left _ _
  exact (add_le_add (min_le_left _ _) (hi.trans hj)).trans (by linarith only [hh.2])

namespace Law
variable (h : Law (f.z sLow) U T) (hn : Near d) (hf : f.Valid d) (hv : 0 < v)
include h hn hf hv

theorem core_bound (hc : Cubic.Cut w c) :
    |front f w v c (obs f U) - back f w v (obs f U)| ≤
      core f w v * T * weight f w v := by
  obtain ⟨a,b,he,h₁,h₂,h₃,h₄⟩ := h.limits hn hf
  have hi := share_bounds hf hc.speed hv
  rw [core,min_mul_of_nonneg _ _ h.norm,min_mul_of_nonneg _ _ (weight_pos hf hc.speed hv).le]
  exact le_min (mix_abs hf hv hc h₁ h₂ (by norm_num) (by norm_num) h.norm
    (by have := hi.1; positivity) he (rate_budget hi))
      (mix_abs hf hv hc h₃ h₄ (sqrt_nonneg _) le_rfl h.norm (by positivity) he (span_budget _ hi))

theorem response_rate (hw : Speed w) : |response f w v U| ≤ dualRate f w v * T := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hw' := weight_pos hf hw hv
  have h₀ : obs f U sLow = 0 := h.last
  rw [response,abs_div,abs_of_pos hw',div_le_iff₀ hw',action_decompose hf hv hc
    (h.obs_cont hf),h₀,mul_zero,mul_zero,zero_add,dualRate,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h.core_bound hn hf hv hc) ?_)
  rw [abs_mul,abs_of_nonneg (share_bounds hf hw hv).1]
  exact (mul_le_mul_of_nonneg_left (h.obs_gap hn hf hw) (share_bounds hf hw hv).1).trans_eq
    (by field_simp)

theorem response_max (hw : Speed w) : |response f w v U| ≤ ceiling f * T :=
  (h.response_rate hn hf hv hw).trans (mul_le_mul_of_nonneg_right (dualRate_le hf hw hv) h.norm)

end Law

end TraceCost

end PeriodicFronts

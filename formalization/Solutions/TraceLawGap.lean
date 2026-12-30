module
public import Solutions.TraceLawSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed and short-distance bounds for the observations of any admissible field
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
variable {U : ℝ → ℝ}

def obs (f : Shape) (U : ℝ → ℝ) (s : ℝ) := U (f.z s)

def gapRate (f : Shape) := min (8/100) (239/1000*√(span f))

namespace Law
variable (h : Law (f.z sLow) U T) (hn : Near d) (hf : f.Valid d)
include h hf

theorem obs_cont : ContinuousOn (obs f U) band := at_crossings hf h.cont

theorem span_sq (hs : s ∈ band) : (obs f U sHigh-obs f U s)^2 ≤ T^2 * span f := by
  have he := h.bound (crossing_mem hf high_band) (crossing_mem hf hs)
    (hf.z_anti hs high_band hs.2)
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_sub (Reset.distance_inc.monotoneOn
    (hf.level hs) (hf.level low_band) (hf.z_anti low_band hs hs.1)) le_rfl) (sq_nonneg _))

theorem obs_gap_short (hw : Speed w) :
    |localGap w (obs f U)| ≤ 239/1000 * √(span f) * T := by
  rw [mul_assoc]
  refine localGap_const hw (h.obs_cont hf) ?_
  intro s hs
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) h.norm)
  rw [sq_abs,mul_pow,sq_sqrt (span_nonneg hf),mul_comm]
  exact h.span_sq hf hs

include hn

theorem obs_gap (hw : Speed w) : |localGap w (obs f U)| ≤ gapRate f * T := by
  rw [gapRate,min_mul_of_nonneg _ _ h.norm]
  refine le_min (gap_bound hw (h.obs_cont hf) h.norm ?_) (h.obs_gap_short hf hw)
  intro t ht hl
  rw [mul_comm _ (T^2)]
  exact (h.bound (crossing_mem hf high_band) (crossing_mem hf (Cubic.level_mem ht))
    (Reset.Z_bounds hf ht).1).trans (mul_le_mul_of_nonneg_left
      (Reset.Z_last_distance hf hn ht hl) (sq_nonneg _))

theorem limits :
    ∃ a b, a^2+b^2 ≤ T^2 ∧
      Limits (obs f U) a (1178/1000) (216/1000) ∧
      Limits (fun s => -obs f U s) b (1178/1000) (216/1000) ∧
      Limits (obs f U) a (√(span f)) 0 ∧
      Limits (fun s => -obs f U s) b (√(span f)) 0 := by
  obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ := h.split
  exact ⟨_,_,he,obs_limits hn hf ha h₁ (h.obs_cont hf) (fun _ _ => rfl),
    obs_limits hn hf hb h₂ (h.obs_cont hf).neg (fun _ _ => rfl),
    along_span hn hf ha h₁ (h.obs_cont hf) (fun _ _ => rfl),
    along_span hn hf hb h₂ (h.obs_cont hf).neg (fun _ _ => rfl)⟩

end Law

end TraceCost

end PeriodicFronts

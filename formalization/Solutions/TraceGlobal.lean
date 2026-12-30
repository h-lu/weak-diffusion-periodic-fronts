module
public import Solutions.TraceShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform and short-distance envelopes valid for every trial pressure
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

open TrialFlow Sweep

def ceiling (f : Shape) := min (798/1000)
  (554/1000*√(span f) + min (8/100) (239/1000*√(span f)))

theorem ceiling_nonneg (f : Shape) : 0 ≤ ceiling f := by
  unfold ceiling
  exact le_min (by norm_num) (add_nonneg (by positivity) (le_min (by norm_num) (by positivity)))

theorem gap_span (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    |localGap w (TrialFlow.signal f w)| ≤ 239/1000 * √(span f) * (TrialFlow.trial d f w).Ni := by
  rw [mul_assoc]
  refine localGap_const hw (signal_cont hf hw) ?_
  intro s hs
  have he := field_segment hf hr (hf.level high_band).1 (hf.z_anti low_band hs hs.1)
    (hf.z_anti hs high_band hs.2)
  rw [field_signal hf _ hs,field_signal hf _ high_band,sub_sq_comm] at he
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (Ni_nonneg _ _ _))
  rw [sq_abs,mul_pow,sq_sqrt (span_nonneg hf),mul_comm]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact sub_le_sub (Reset.distance_inc.monotoneOn (hf.level hs)
    (hf.level low_band) (hf.z_anti low_band hs hs.1)) le_rfl

theorem response_ceiling (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤ ceiling f * (TrialFlow.trial d f w).Ni := by
  obtain ⟨a,b,ha,h,h'⟩ := span_limits hn hf hw hr
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hv := velocity_pos hf hw (levels_open hy) hp
  have hi := share_bounds hf hw hv
  have hh := mix_abs hf hv hc h h' (sqrt_nonneg _) le_rfl (Ni_nonneg d f w)
    (by positivity) ha (span_budget _ hi)
  rw [ceiling,min_mul_of_nonneg _ _ (Ni_nonneg _ _ _)]
  refine le_min (uniform_rate hn hf hw hr hp hy) ?_
  apply le_of_mul_le_mul_right _ (weight_pos hf hw hv)
  rw [← abs_of_pos (weight_pos hf hw hv),← abs_mul,abs_of_pos (weight_pos hf hw hv)]
  have he := response_decompose hf hc hp hy
  dsimp only at he
  rw [he,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [abs_mul,abs_of_nonneg hi.1,mul_comm _ (weight f w _),
    min_mul_of_nonneg _ _ (Ni_nonneg _ _ _)]
  exact mul_le_mul (hi.2.trans (weight_lower hf hw hv).le)
    (le_min (gap_abs hn hf hw hr) (gap_span hf hw hr)) (abs_nonneg _) (weight_pos hf hw hv).le

end TraceCost

end PeriodicFronts

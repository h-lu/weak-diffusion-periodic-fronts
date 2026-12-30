module
public import Solutions.TraceMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform strict response estimate down to the open mass endpoint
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

theorem gap_scaled (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hv : 0 < v) :
    |share f w v * localGap w (TrialFlow.signal f w)| ≤
      (153/1000*share f w v)*(TrialFlow.trial d f w).Ni * weight f w v := by
  have hh := (share_bounds hf hw hv).1
  rw [abs_mul,abs_of_nonneg hh]
  refine (mul_le_mul_of_nonneg_left (gap_abs hn hf hw hr) hh).trans ?_
  have hc : 8/100 ≤ 153/1000*weight f w v := by linarith only [weight_lower hf hw hv]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg hh (Ni_nonneg d f w))]

theorem signed_rate (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤
      (345/1000 + 861/1000*share f w (velocity f w y p)) * (TrialFlow.trial d f w).Ni := by
  obtain ⟨a,b,ha,h,h'⟩ := signed_limits hn hf hw hr
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hv := velocity_pos hf hw (levels_open hy) hp
  have hi := share_bounds hf hw hv
  have hh := mix_abs hf hv hc h h' (by norm_num) (by norm_num) (Ni_nonneg d f w)
    (by have := hi.1; positivity) ha (rate_budget hi)
  apply le_of_mul_le_mul_right _ (weight_pos hf hw hv)
  rw [← abs_of_pos (weight_pos hf hw hv),← abs_mul,abs_of_pos (weight_pos hf hw hv)]
  have he := response_decompose hf hc hp hy
  dsimp only at he
  rw [he]
  refine (abs_add_le _ _).trans ?_
  linarith only [hh,gap_scaled hn hf hw hr hv]

theorem uniform_rate (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤ 798/1000 * (TrialFlow.trial d f w).Ni := by
  refine (signed_rate hn hf hw hr hp hy).trans
    (mul_le_mul_of_nonneg_right ?_ (Ni_nonneg _ _ _))
  linarith only [(share_bounds hf hw (velocity_pos hf hw (levels_open hy) hp)).2]

theorem min_rate (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤
      min (rate f) (798/1000) * (TrialFlow.trial d f w).Ni := by
  rw [min_mul_of_nonneg _ _ (Ni_nonneg _ _ _)]
  exact le_min (response_abs hn hf hw hr hp hy) (uniform_rate hn hf hw hr hp hy)

end TraceCost

end PeriodicFronts

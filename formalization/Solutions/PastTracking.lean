module
public import Solutions.PastDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform tracking on each bounded time interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

namespace Batch
variable {B : Batch d}

theorem pace_dist (hf : Flight ν T κ V δ U Φ) (s t : ℝ) :
    dist (Φ s) (Φ t) ≤ 2*V*|s-t| := by
  have hp := hf.pace s t 0
  rw [neg_zero, exp_zero,one_mul] at hp
  rw [mul_assoc]
  exact (dist_gap hf.pos.le _ _).trans (mul_le_mul_of_nonneg_left hp (by norm_num))

variable {hε : 0 < ε} {hη : 0 < η}

theorem Legal.track (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ)
    (hl : SegmentLipschitz (evolveX hε hη) Φ H L ρ) (hL : 0 < L)
    (hi : j ≤ i) (hd : dist ((B.chain i).state j) (Φ ((B.chain i).phase j)) ≤ ρ)
    (ht : j*T+t ∈ Icc 0 H) :
    dist ((B.family T hε hη).Y i t) (Φ (B.phase i+t)) ≤
      (L*M+2*V*(j*M))*B.amp i := by
  have hv := hf.constant
  have h₁ := (hl _ _ hd _ ht).trans (mul_le_mul_of_nonneg_left
    ((h.laws i).close _ hi) hL.le)
  rw [h.correct,← h.restart hf.span hi ht.1] at h₁
  have h₂ := pace_dist hf (B.phase i+t+B.misfit T j i) (B.phase i+t)
  rw [add_sub_cancel_left] at h₂
  rw [add_mul,mul_assoc L,mul_assoc (2*V)]
  exact (dist_triangle _ _ _).trans (add_le_add h₁
    (h₂.trans (mul_le_mul_of_nonneg_left (h.misfit hi) (by positivity))))

theorem Legal.valid (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (hc : RegularPeriodic ε η Φ)
    (c : ProfileControl ε ν H K Φ n) : (B.family T hε hη).Valid ε η Φ := by
  refine ⟨h.pos,h.small,h.center,fun t => ?_⟩
  have ht := hf.span
  have hM := h.cost
  have hV := hf.constant
  obtain ⟨j,hj⟩ := exists_nat_gt ((1-t)/T)
  have hj' := (div_lt_iff₀ ht).mp hj
  obtain ⟨L,hL,ρ,hρ,hl⟩ := segment_lip c hc hε hη hf.pos (j*T+(t+1))
  refine ⟨L*M+2*V*(j*M),by positivity,?_⟩
  filter_upwards [h.local j hρ] with i hi
  intro r hr
  have ha : 0 < j*T+r := by linarith only [hr.1,hj']
  have hb : j*T ≤ i*T := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.1) ht.le
  exact ⟨family_slice B hε hη (by linarith only [ha,hb]),
    h.track hf hl hL hi.1 hi.2 ⟨ha.le,add_le_add_right hr.2 _⟩⟩

theorem Legal.system (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (hc : RegularPeriodic ε η Φ)
    (c : ProfileControl ε ν H K Φ n) :
    ((B.family T hε hη).linear Φ n).Linear ε η (electric (translates Φ B.center))
      (Family.refN n B.center) :=
  (h.valid hf hc c).system hε hη hc c.rep c.smooth.continuous

end Batch

end PastFlow

end Attract

end PeriodicFronts

module
public import Solutions.PressureAdvance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A future bound for the scaled drift by the current pressure envelope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C e w M T : ℝ}

structure FutureWindow (ε η C D w T : ℝ) : Prop where
  tol : w ∈ Ioc 0 D
  time : 0 < T
  long : D < w*T
  slow : 5*ε*C^2*D*T ≤ w
  fast : 20*η*D ≤ w

namespace MiddleBox

theorem future_drop (h : MiddleBox ε η K a b C) (hY : CompleteIn ε η K Y)
    (hn : FullProfile ε Y n) (he : |e| = 1) (hw : FutureWindow ε η C (b-a) w T)
    (hu : pressureUpper (Y 0) e w M) (hk : M + 4*C*w < e*scaledDrift ε (Y 0))
    (ht : t ∈ Icc 0 T) (hs : e*sensor Y t ≤ e*sensor Y 0) :
    ∃ v : ℝ, HasDerivAt (fun r => e*sensor Y r) v t ∧ v ≤ -2*ε*w := by
  have h₀ := (hY.2 0).1
  have hp := (hY.2 t).1
  have hε := h.visc
  have hc := h.pos
  have hD := h.width
  have hT := hw.tol.1
  have hl := h.reverse_order h₀ hp he hs
  have hd : M + 3*C*w ≤ e*scaledDrift ε (Y t) := by
    linarith only [hk,hl,hw.fast,mul_le_mul_of_nonneg_right h.large hT.le]
  have hb := h.sep _ hp
  have h₁ := h.upper_advance hY hn he hw.tol hu ht.1 _ (levels_open (h.stateZ_mem hp))
  have h₂ := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 5*ε*C^2*(b-a) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hd (B_pos (levels_open (h.stateZ_mem hp))).le
  have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hb) hT.le
  refine ⟨_,(hn.sensor_pressure hY.1 h.visc h.relax t).const_mul e,?_⟩
  have hg : e*(stateP (Y t) (stateZ (Y t)) - B (stateZ (Y t))*scaledDrift ε (Y t)) ≤ -w := by
    linarith only [h₁,h₂,h₃,h₄,hw.slow]
  linarith only [mul_le_mul_of_nonneg_left hg hε.le]

theorem future_control (h : MiddleBox ε η K a b C) (hp : p ∈ K)
    (he : |e| = 1) (hw : FutureWindow ε η C (b-a) w T)
    (hu : pressureUpper p e w M) :
    e*scaledDrift ε p ≤ M + 4*C*w := by
  by_contra! hk
  obtain ⟨Y,n,hY,hn,rfl⟩ := h.traj hp
  let f := fun t => e*sensor Y t
  have hc : Continuous f := continuous_const.mul hY.1.sensor_cont
  have hε := h.visc
  have h₀ := hw.tol.1
  have hs : ∀ t ∈ Ioo 0 T, f t < f 0 := by
    intro t ht
    refine below_barrier hc.continuousOn ht.1 le_rfl ?_
    intro r hr heq
    obtain ⟨v,hv,hu⟩ := h.future_drop hY hn he hw hu hk
      (Icc_subset_Icc_right ht.2.le hr) heq.le
    exact ⟨_,hv,hu.trans_lt (by linarith only [mul_pos hε h₀])⟩
  have hi := rate_upper hw.time hc.continuousOn fun s hs' =>
    h.future_drop hY hn he hw hu hk (Ioo_subset_Icc_self hs') (hs _ hs').le
  have hl := (signed_le he _).trans (h.oscillation hp (hY.2 T).1)
  change e*(sensor Y 0 - sensor Y T) ≤ _ at hl
  linarith only [hi,hl,mul_lt_mul_of_pos_left hw.long hε]

end MiddleBox
end PeriodicFronts


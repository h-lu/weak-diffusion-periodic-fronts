module
public import Solutions.PassPreSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Relative clock control all the way to the fold
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

def afterC (m C : ℝ) := (C+10240)*periodC m

theorem periodC_pos (hm : 0 < m) : 0 < periodC m := by
  have := lo_pos hm
  unfold periodC
  positivity

theorem afterC_pos (hm : 0 < m) (hC : 0 < C) : 0 < afterC m C :=
  mul_pos (by positivity) (periodC_pos hm)

structure Conditions (m C η ρ : ℝ) : Prop where
  scale : Scale η ρ
  tiny : η ≤ m/100000
  small_exit : exitC m C*η ≤ 1/2
  approach : 400*C*ρ^2 ≤ m
  depart : afterC m C*ρ^2 ≤ 1/2

theorem conditions_ev (hm : 0 < m) (C : ℝ) :
    Small fun _ η => Conditions m C η (root η) := by
  have h₁ := sq_zero.const_mul (400*C)
  have h₂ := sq_zero.const_mul (afterC m C)
  rw [mul_zero] at h₁ h₂
  apply small_iff.mpr
  filter_upwards [scale_ev,(land_ev hm C).ev,h₁.eventually_lt_const hm,
    h₂.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with p hs he hu hv
  exact ⟨hs,he.1,he.2,hu.le,hv.le⟩

structure Estimate (m C M η ρ : ℝ) (U T : Arc) (a b c e j o : ℝ) (f : ℝ → ℝ) : Prop
    extends Land m C M η U T a b c e j o f where
  scale : Scale η ρ
  approach : 400*C*ρ^2 ≤ m
  depart : afterC m C*ρ^2 ≤ 1/2

theorem Comparison.estimate (h : Comparison m C M η U T a b c e j o f)
    (hs : Conditions m C η ρ) : Estimate m C M η ρ U T a b c e j o f :=
  ⟨⟨h,hs.tiny,hs.small_exit⟩,hs.scale,hs.approach,hs.depart⟩

namespace Estimate
variable (p' : Estimate m C M η ρ U T a b c e j o f)
include p'

theorem z_pre (ht : t ∈ Icc a b) :
    |gapZ U T f t| ≤ preC m C*T.h (f t)*budget U T M := by
  have hm := p'.fst.pos
  have hC := p'.const_pos
  have hf := p'.pre ht
  have hp := p'.snd.h_pos (Icc_subset_Icc_right (p'.snd.fold_time.2.trans
    p'.snd.bridge_time).le hf)
  have h₀ := p'.at_exit.trans (pre_start hm hC p'.budget_nn p'.fst.relax
    (p'.snd.approach_size p'.scale hf).1)
  have hh : t ≤ U.stop := ht.2.trans p'.b_stop.le
  refine stay_abs ht.1 (p'.gapZ_cont.mono (Icc_subset_Icc p'.fst.time.1.le hh)) h₀ ?_
  intro s hs hz
  have hi : s ∈ Ioo a U.stop := ⟨hs.1,hs.2.trans_le hh⟩
  have hj := Ioo_subset_Icc_self hi
  have hk := p'.after hj
  have hc := p'.pre (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs))
  have hu : f s ≤ f t := p'.strict.monotoneOn (Icc_subset_Icc_left p'.fst.time.1.le hj)
    ⟨p'.fst.time.1.le.trans ht.1,hh⟩ hs.2.le
  have hl := p'.snd.approach_compare p'.scale ⟨hc.1,hu⟩ hf
  have he := p'.snd.ascend (f s) ((p'.snd.pre hc).2.trans fold_bridge.le)
  refine ⟨_,p'.dgapZ hi,pre_sign he (p'.snd.h_pos hk) ?_
    (pre_large hm hC p'.error_nn p'.err_le hp hl hz.le) (p'.driver_same hj)⟩
  linarith only [mul_le_mul_of_nonneg_left (p'.snd.approach_size p'.scale hc).2 hC.le,p'.approach]

theorem rate_pre (ht : t ∈ Icc a b) (hi : t ∈ Ioo a U.stop) :
    |1-deriv f t| ≤ preC m C*budget U T M := by
  have hp := p'.snd.h_pos (p'.after (Ioo_subset_Icc_self hi))
  rw [p'.dright_eq hi,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [p'.z_pre ht]

theorem z_quadratic (ht : t ∈ Icc a b) :
    |gapZ U T f t| ≤ 200*preC m C*ρ^2*budget U T M := by
  have hh := (p'.snd.approach_size p'.scale (p'.pre ht)).2
  apply (p'.z_pre ht).trans
  apply mul_le_mul_of_nonneg_right _ p'.budget_nn
  linarith only [mul_le_mul_of_nonneg_left hh (preC_pos p'.fst.pos p'.const_pos).le]

end Estimate

end Passage

end PeriodicFronts

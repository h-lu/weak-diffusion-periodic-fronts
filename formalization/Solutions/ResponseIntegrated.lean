module
public import Solutions.ResponseMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A spatial moment bound with both pressure endpoints
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
include hn hf hw h

theorem integrated (hp : 0 < p) (he : p ≤ q) (hl : l ∈ Ioc (0:ℝ) 1)
    (hwid : ∀ t ∈ Icc p q, l ≤ widthEnd d f w t)
    (hu : u ≤ p * reach f) (hv : r ≤ q * reach f) (hs : Panel H X C u r m v 1) :
    |∫ t in p..q, (TrialFlow.trial d f w).primitive t 1| ≤
      (q-p)*moment l m v*(TrialFlow.trial d f w).Ni := by
  let N := (TrialFlow.trial d f w).Ni
  have hi : Continuous (fun x => cutWeight l x*(m+v*x^2)) :=
    (cutWeight_cont _).mul (by fun_prop)
  have hj : IntegrableOn (fun x => cutWeight l x*(m+v*x^2)) (Ico 0 1) :=
    hi.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [swap hn hf hw hp he,← evaluate hl,← integral_const_mul,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on (slice_int hn hf hw hp he).abs
    ((hj.const_mul (q-p)).mul_const N) measurableSet_Ico (fun x hx => ?_))
  have hx' : x ∈ levels := hx
  have hh := (B_pos (levels_open hx')).le
  have hu' : u*B x ≤ p*(B x*reach f) :=
    (mul_le_mul_of_nonneg_right hu hh).trans_eq (by ring)
  have hv' : r*B x ≤ q*(B x*reach f) :=
    (mul_le_mul_of_nonneg_right hv hh).trans_eq (by ring)
  have ha := hs.allows (pow_le_one₀ hx.1 hx.2.le (n := 2))
  have hb := ShareBound.mono (mul_nonneg hs.p_nonneg hh) (mul_nonneg hs.q_nonneg hh) hu' hv'
  exact (slice_abs hn hf hw h hp he hl.1 hwid hx' (ha.weaken hb le_rfl)).trans_eq (by
    ring)

end ResponseChord

end PeriodicFronts

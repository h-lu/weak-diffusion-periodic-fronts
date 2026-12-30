module
public import Solutions.ShareSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed response bounds using both pressure endpoints
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShareBound
open TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {E : ℝ} (hf : f.Valid d) (hw : Speed w)
  (h : Limits (TrialFlow.signal f w) a H X)
  (h' : Limits (fun s => -TrialFlow.signal f w s) b H X)
  (hH : 0 ≤ H) (hX : 0 ≤ X)
  (hc : 0 ≤ C) (hk : localGap w (TrialFlow.signal f w) ≤ C)
  (he : 0 ≤ E) (hl : -localGap w (TrialFlow.signal f w) ≤ E)
include hf hw h h' hH hX hc hk he hl

theorem interval (hx : x ∈ levels) (hp : 0 < p) (hpq : p ≤ q) :
    let R := ∫ t in p..q, (TrialFlow.trial d f w).response t x
    let k := B x * reach f
    R ≤ (q-p) * upper a b C H X (average (p*k) (q*k)) ∧
    -R ≤ (q-p) * upper b a E H X (average (p*k) (q*k)) := by
  have hi := TrialFlow.response_int hf hw hx hp (hp.trans_le hpq)
  have hm := mul_pos (B_pos (levels_open hx)) (reach_pos hf)
  dsimp only
  constructor
  · refine majorize hp hpq hm hi ?_
    intro t ht
    rw [← mul_assoc]
    exact (signed hf hw h h' hH hX hc hk he hl hx (hp.trans_le ht.1)).1
  rw [← intervalIntegral.integral_neg]
  refine majorize hp hpq hm hi.neg ?_
  intro t ht
  rw [← mul_assoc]
  exact (signed hf hw h h' hH hX hc hk he hl hx (hp.trans_le ht.1)).2

theorem oriented (hx : x ∈ levels) (hp : 0 < p) (hq : 0 < q)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ p * (B x * reach f)) (hv' : v ≤ q * (B x * reach f)) :
    (∫ t in p..q, (TrialFlow.trial d f w).response t x) ≤
      max (q-p) 0 * upper a b C H X (average u v) +
      max (p-q) 0 * upper b a E H X (average u v) := by
  have hm := mono hu hv hu' hv'
  rcases le_total p q with hl'|hl'
  · rw [max_eq_left (sub_nonneg.mpr hl'),max_eq_right (sub_nonpos.mpr hl'),zero_mul,add_zero]
    exact (interval hf hw h h' hH hX hc hk he hl hx hp hl').1.trans
      (mul_le_mul_of_nonneg_left (upper_mono _ _ _ _ _ hm) (sub_nonneg.mpr hl'))
  rw [max_eq_left (sub_nonneg.mpr hl'),max_eq_right (sub_nonpos.mpr hl'),zero_mul,zero_add,
    intervalIntegral.integral_symm]
  rw [average_comm] at hm
  exact (interval hf hw h h' hH hX hc hk he hl hx hq hl').2.trans
    (mul_le_mul_of_nonneg_left (upper_mono _ _ _ _ _ hm) (sub_nonneg.mpr hl'))

end ShareBound

end PeriodicFronts

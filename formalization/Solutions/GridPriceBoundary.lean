module
public import Solutions.GridPriceMin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A boundary pressure floor from both radial endpoints
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}

def Frame.priceAt (S : Frame) (j : ℕ) :=
  downDiv j ((1+S.crossing)*(S.gap+S.tariff*(atGrid j*atGrid j))).hi

def Frame.boundary (S : Frame) :=
  max S.minimum (min (S.priceAt S.radius.lo) (S.priceAt S.radius.hi))

theorem Inside.priceAt (h : Inside d (G 0) S) (hp : Recur.Peak d w G)
    (hi : i ≤ S.priceAt j) :
    val i*(1+(G 0).z sLow)*Plan.gap d +
      val i*(1+(G 0).z sLow)*JointMass.tariff (G 0)*(val j)^2 ≤ val j := by
  have hf := hp.occurs.1 0
  have hg : 0 < Plan.gap d := lt_trans (by norm_num) (gap_lower hp)
  have hr := JointMass.tariff_pos hf
  have ht := add_pos_of_pos_of_nonneg hg (mul_nonneg hr.le (sq_nonneg (val j)))
  have hw := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hf.level low_band).1) ht
  have he := (exact_one.add (h.crossing hf)).mul
    ((h.gap hp.near).add (h.tariff.mul (grid j).sq))
  have hv := (le_div_iff₀ hw).mp ((mono hi).trans (div_low hw le_rfl he.2))
  linarith only [hv]

theorem Inside.boundary (h : Inside d (G 0) S) (hp : Recur.Peak d w G) :
    (S.price S.boundary).Bounds (G 0) (press (G 0) w ((G 0).z sLow)) := by
  have hf := hp.occurs.1 0
  have hz := hf.level low_band
  have hg : 0 < Plan.gap d := lt_trans (by norm_num) (gap_lower hp)
  have hr := JointMass.tariff_pos hf
  have hm : 0 < JointMass.amount d (G 0) :=
    add_pos_of_pos_of_nonneg hg (mul_nonneg hr.le (sq_nonneg _))
  have ht := add_pos_of_pos_of_nonneg zero_lt_one hz.1
  apply h.price
  rw [Frame.boundary,max_eq]
  refine max_le (h.pressure hp hz).1 ?_
  let i := min (S.priceAt S.radius.lo) (S.priceAt S.radius.hi)
  have he := quadratic_ends (mul_nonneg (mul_nonneg (nn i) ht.le) hr.le)
    h.radius.interval (h.priceAt hp (min_le_left _ _)) (h.priceAt hp (min_le_right _ _))
  apply le_of_mul_le_mul_right _ ht
  apply le_of_mul_le_mul_right _ hm
  apply le_trans _ (LowerPrice.boundary_price hf hp.speed)
  unfold JointMass.amount
  unfold LowerPrice.length
  change val i * _ * _ ≤ _
  linarith only [he]

end Grid

end PeriodicFronts

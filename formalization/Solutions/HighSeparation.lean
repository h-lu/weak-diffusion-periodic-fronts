module
public import Solutions.HighSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two orders of the point defining the interior pressure comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def Back (r t : ℝ) : Prop :=
  r ≤ 9/10 ∨ (r ≤ 97/100 ∧ 11/40 ≤ t) ∨ 7/10 ≤ t

def Front (l t : ℝ) : Prop := 1-l ≤ t*(1+l) ∨ 7/10 ≤ t

theorem quarter_shift (hX : 0 < X) :
    x/2-X/16 ≤ x^2/X := by
  rw [le_div_iff₀ hX]
  linarith only [sq_nonneg (x-X/4)]

theorem middle_sep (hz : z ∈ levels) (hp : 0 < z) (hX : 6 ≤ distance z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hxy : x ≤ y) (hv : y ≤ 97/100) :
    TraceCost.separation z y x ≤ distance z/4+11/40 := by
  rw [sep_eq hz hp hy hx,abs_of_nonneg (sub_nonneg.mpr
    (Reset.distance_inc.monotoneOn (shorter hz hx) (shorter hz hy) hxy))]
  have hu := quarter_shift (x := firstCol z y-firstCol z x) (dist_pos hz hp)
  have hl := log_le_log (add_pos_of_pos_of_nonneg one_pos hy.1)
    (show 1+y ≤ 2 by linarith only [hy.2,hz.2])
  have hn := log_nonneg (le_add_of_nonneg_right hx.1 : 1 ≤ 1+x)
  unfold firstCol tailLog at *
  linarith only [hu,hl,hn,Real.log_two_lt_d9,Reset.distance_nonneg (shorter hz hx),
    middle_distance (shorter hz hy) hv,hX]

theorem left_sep (hz : z ∈ levels) (hp : 0 < z) (hX : 6 ≤ distance z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hxy : x ≤ y) (hv : y ≤ r)
    (ht : 0 ≤ t) (ha : Back r t) :
    TraceCost.separation z y x ≤ distance z/4+t := by
  rcases ha with he|⟨he,hr⟩|he
  · have hu := separation_bound hz hp hy hx
    rw [abs_of_nonneg (sub_nonneg.mpr
      (Reset.distance_inc.monotoneOn (shorter hz hx) (shorter hz hy) hxy))] at hu
    have hh := Reset.distance_inc.monotoneOn (shorter hz hy)
      (by constructor <;> norm_num : 9/10 ∈ levels) (hv.trans he)
    linarith only [hu,hh,inner_distance,hX,ht,Reset.distance_nonneg (shorter hz hx)]
  · exact (middle_sep hz hp hX hx hy hxy (hv.trans he)).trans (add_le_add_right hr _)
  exact (RationalResponse.separation_quarter hz hp hy hx).trans (add_le_add_right he _)

end HighZone

end PeriodicFronts

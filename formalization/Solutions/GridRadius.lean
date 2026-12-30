module
public import Solutions.GridInner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Grid enclosures for the mass gap as a function of the cap radius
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

def ratioRange : Band := ⟨1792651*10^42,1792652*10^42⟩

theorem ratio_hit : Hit ratioRange Observation.ratio := by
  have h := Observation.ratio_bounds
  constructor
  · exact le_trans (by norm_num [ratioRange,val,base]) h.1.le
  exact h.2.le.trans (by norm_num [ratioRange,val,base])

def Band.complement (P : Band) : Band := 1-P

theorem Hit.complement (hp : Hit P x) (hx : x ≤ 1) : Hit P.complement (1-x) :=
  exact_one.sub hp hx

theorem Hit.twice_sub (hp : Hit P x) (hi : P.hi ≤ base) : Hit (2-P) (2-x) := by
  have hh := hp.2.trans (closed hi).2
  exact (numeral 2).sub hp (by linarith only [hh])

theorem denom_pos (hi : P.hi ≤ base) : 0 < ((2-P)*(2-P)).lo := by
  have he : base ≤ (2-P).lo := by
    change base ≤ 2*base-P.hi
    rw [two_mul]
    omega
  change 0 < downMul (2-P).lo (2-P).lo
  apply Nat.div_pos _ base_pos
  have ht : 1 ≤ (2-P).lo := base_pos.trans_le he
  exact he.trans (Nat.le_mul_of_pos_right _ ht)

def gapRange (P : Band) := (ratioRange*(P*P))/((2-P)*(2-P))

theorem gap_hit (hn : Near d) (hp : Hit P (capLength d)) (hi : P.hi ≤ base) :
    Hit (gapRange P) (gap d) := by
  have ht := (ratio_hit.mul hp.sq).div (hp.twice_sub hi).sq (denom_pos hi)
  have he : 0 < 2-capLength d := by linarith only [(cap_spec hn).1.2]
  exact ht.replace ((div_eq_iff (pow_ne_zero 2 he.ne')).mpr (Observation.gap_ratio hn).symm)

end Grid

end PeriodicFronts

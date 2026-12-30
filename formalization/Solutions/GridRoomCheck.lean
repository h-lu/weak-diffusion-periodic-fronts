module
public import Solutions.GridRoomSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Checking the slope estimate at both radial endpoints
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
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}
variable {D : LineTest} {width₀ : ℕ}

def Frame.roomOK (S : Frame) (o j n : ℕ) :=
  let a := S.radius.correction
  let b := 1+S.crossing
  let c := atGrid (S.coefficient j).lo
  let s := atGrid n
  S.amountAt S.radius.lo o && S.amountAt S.radius.hi o &&
  (atGrid o*(a*a)*S.cap).le (b*(c*c)*(s*s))

theorem room_slope (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : TrialFlow.project d (G 0) w < center d (G 0) w)
    (hj : val j ≤ JointMass.radius d (G 0) w) (he : S.roomOK o j n = true) :
    Slope d (G 0) w n := by
  simp only [Frame.roomOK,Bool.and_eq_true] at he
  obtain ⟨⟨ha,hb⟩,hs⟩ := he
  have hf := hp.occurs.1 0
  have hu := amount_ends hp.near.1.le (JointMass.tariff_pos hf).le (nn _) h.radius.interval
    (h.amountAt hp.near ha) (h.amountAt hp.near hb)
  have ht := room_estimate hp ho (k := val o) hu
  have hx := exact_one.add (h.crossing hf)
  have hy := grid (S.coefficient j).lo
  have hm := (((grid o).mul h.radius.correction.sq).mul h.cap).le
    ((hx.mul hy.sq).mul (grid n).sq) hs
  have hv := hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy.nn (h.coefficient hp.near hj) 2) hx.nn) (sq_nonneg _))
  have hz := add_pos_of_pos_of_nonneg zero_lt_one (hf.level low_band).1
  exact reduce_sq (mul_pos hz (sq_pos_of_pos (coefficient_pos hp.near hf hp.speed)))
    (CutCost.No_nonneg _ _ _) ht hv (nn _)

def LowerTest.roomOK (A : LowerTest) (S : Frame) (n : ℕ) (U : Price) (o : ℕ) :=
  let L := A.project.lower S
  A.project.ok S && U.widthOK S A.pivot &&
    S.roomOK o A.pivot A.slope &&
    A.comparison.commonOK S L &&
    A.comparison.chargedOK S n A.panels L U A.slope

theorem LowerTest.noLowerRoom {A : LowerTest} (hn : Grid.Norm S (val n))
    (ha : F.ok S = true) (he : A.roomOK S n F.price o = true) : NoLower S := by
  intro d w G hp h ho
  simp only [LowerTest.roomOK,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨hj,hw⟩,hs⟩,hx⟩,hb⟩ := he
  have hl := A.project.lower_bound hp h ho hj
  have hu := F.bound hp h ha
  have hi := radius_below hp h ho hu hw
  have hk := room_slope hp h ho hi hs
  apply A.comparison.displaced hp h (A.comparison.common hp h hl hx) hn _ _ hb hk
  · rwa [min_eq_right ho.le]
  · rwa [max_eq_left ho.le]

end Grid

end PeriodicFronts

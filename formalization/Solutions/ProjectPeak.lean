module
public import Solutions.ProjectPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A necessary determinant inequality at any positive entropy maximum
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem necessary (hx : 0 < x) (hC : 0 < C)
    (h : x^2 + C*y^2 ≤ a*x^2 + 2*r*x*y) : (1-a)*C ≤ r^2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
  linarith only [mul_le_mul_of_nonneg_right h hC.le,sq_nonneg (r*x-C*y)]

theorem peak_determinant (hp : Recur.Peak d w G)
    (hi : let b := TrialFlow.trial d (G 0) w
          2*(b.first+b.second) ≤ a*b.Ni^2)
    (ho : let b := TrialFlow.trial d (G 0) w
          b.third+b.fourth ≤ r*b.Ni*b.No) :
    (1-a)*(1-(TrialFlow.trial d (G 0) w).Eo) ≤ r^2 := by
  have hz := (hp.occurs.1 0).level low_band
  have hc : 0 < 1-(TrialFlow.trial d (G 0) w).Eo := by
    rw [Eo_eq]
    exact lt_of_lt_of_le (by norm_num) (Dissipation.outside_gap (edgeCost_upper hp.near hz))
  have ht := hp.threshold
  dsimp only at ht hi ho
  apply necessary (interior_pos hp) hc (y := (TrialFlow.trial d (G 0) w).No)
  linarith only [ht,hi,ho]

def innerPrice (d : ℝ) (f : Shape) (x : ℝ) :=
  2*ceiling f * √(Stationary.distance (f.z sLow)) * f.z sLow +
    2*ceiling f * √(diag (f.z sLow) x) * max (1-f.z sLow) (capLength d/2)

def mixedPrice (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  ceiling f * (projectPrice d f w (Ceiling.scaled d) + tailNorm d f w)

theorem mixed_bound (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) :
    let b := TrialFlow.trial d (G t) w
    b.third + b.fourth ≤ mixedPrice d (G t) w * b.Ni * b.No := by
  have hf := ho.1 t
  have hr := occurs_regular ho hn.low hw t
  have h₁ := le_trans (le_abs_self _) (third_norm hn hf hw hr (Ceiling.scaled_pos hn.low)
    (fun _ hx => (Ceiling.scaled_pressure ho hn.low hw t hx).le))
  have h₂ := le_trans (le_abs_self _) (fourth_abs hn hf hw hr)
  exact (add_le_add h₁ h₂).trans_eq (by unfold mixedPrice; ring)

theorem coarse_obstruction (hp : Recur.Peak d w G)
    (hx : x ∈ Icc 0 ((G 0).z sLow))
    (he : press (G 0) w x = project d (G 0) w) :
    (1-innerPrice d (G 0) x)*(1-TrialFlow.edgeCost d ((G 0).z sLow)) ≤ mixedPrice d (G 0) w ^ 2 := by
  have hf := hp.occurs.1 0
  have hr := occurs_regular hp.occurs hp.near.low hp.speed 0
  rw [← Eo_eq d (G 0) w]
  refine peak_determinant hp ?_ (mixed_bound hp.near hp.speed hp.occurs 0)
  dsimp only
  rw [mul_add,innerPrice,add_mul]
  exact add_le_add (first_size hp.near hf hp.speed hr)
    (second_size hp.near hf hp.speed hr hx he)

end CutCost

end PeriodicFronts

module
public import Solutions.ShortExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Point evaluation beyond a lower bound for the observed levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary Green TraceCost TrialFlow Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def square (z k x : ℝ) := k^2 * distance z + (1-2*k)*firstCol z x + tailLog z x

theorem diagonal (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) (k : ℝ) :
    diag z x ≤ square z k x := by
  have hi := dist_pos hz hp
  rw [diag_eq hz hp hx,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hi]
  have h := sq_nonneg (k*distance z - firstCol z x)
  unfold square firstCol at *
  linarith only [h]

theorem square_anti (hz : z ∈ levels) (hx : x ∈ Icc 0 z) (hl : l ∈ Icc 0 x)
    (hk : 1/2 ≤ k) : square z k x ≤ square z k l := by
  have hi := col_mono z (shorter (shorter hz hx) hl) (shorter hz hx) hl.2
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonpos_left hi (by linarith only [hk]))) (sub_le_sub_left
      (Real.log_le_log (by linarith only [hl.1]) (add_le_add_right hl.2 _)) _)

theorem two_ends (hz : z ∈ levels) (hl : 0 ≤ l) (hr : r ≤ z) (hx : x ∈ Icc l r) (k : ℝ) :
    square z k x ≤ max (square z k l) (square z k r) := by
  have hi (y : ℝ) (hy : y ∈ Icc 0 z) :
      MeanTrace.normSq z (MeanTrace.adjust z 0 0 k) 1 y = square z k y := by
    rw [MeanTrace.price_eq hz hy]
    unfold MeanTrace.price square firstCol
    ring
  have ht := MeanTrace.endpoints hz (MeanTrace.ordered z 0 k (le_refl 0) hz) zero_le_one hl hr hx
  rwa [hi x ⟨hl.trans hx.1,hx.2.trans hr⟩,hi l ⟨hl,hx.1.trans (hx.2.trans hr)⟩,
    hi r ⟨hl.trans (hx.1.trans hx.2),hr⟩] at ht

theorem uniform (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) (hl : l ∈ Icc 0 x)
    (hk : 1/2 ≤ k) (hs : square z k l ≤ H^2) : diag z x ≤ H^2 :=
  (diagonal hz hp hx k).trans ((square_anti hz hx hl hk).trans hs)

end ObservationRate

end PeriodicFronts

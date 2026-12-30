module
public import Solutions.HighConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Three potentials for the full normalized deficit interval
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

open PowerHardy GeometricLoss

theorem small_test (hs : s ∈ Icc (0:ℝ) (3/10)) : Test 10 (3/5) 2 s := by
  refine ⟨s,1/2,0,3*s,?_,by linarith only [sq_nonneg s]⟩
  refine bernstein (by norm_num) (by constructor <;> norm_num) hs.1
    (by linarith only [hs.2]) (by linarith only [hs.1]) ?_
  unfold certify coeffs
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hs.1,hs.2,sq_nonneg s,sq_nonneg (s-1/4)]

theorem medium_test (hs : s ∈ Icc (3/10:ℝ) (54/100)) : Test 10 (3/5) 2 s := by
  have hh : Fits 10 (3/5) (55/100) 1 (-55/100) (1642/1000) := by
    apply PowerHardy.bernstein <;> norm_num [certify,coeffs]
  exact test_interval hh (by norm_num) hs (by norm_num) (by norm_num)

theorem large_test (hs : s ∈ Icc (54/100:ℝ) 1) : Test 10 (3/5) 2 s := by
  have hh : Fits 10 (3/5) (11/10) (115/100) (-1) (3335/1000) := by
    apply PowerHardy.bernstein <;> norm_num [certify,coeffs]
  exact test_interval hh (by norm_num) hs (by norm_num) (by norm_num)

theorem test (hl : 10 ≤ l) (hs : s ∈ Ioc (0:ℝ) 1) : Test l (3/5) 2 s := by
  refine Test.grow (l := 10) (H := 2) ?_ hl le_rfl
  rcases le_total s (3/10) with hu|hu
  · exact small_test ⟨hs.1.le,hu⟩
  rcases le_total s (54/100) with hv|hv
  · exact medium_test ⟨hu,hv⟩
  exact large_test ⟨hv,hs.2⟩

end HighZone

end PeriodicFronts

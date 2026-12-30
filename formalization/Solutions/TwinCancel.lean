module
public import Solutions.TwinInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A branch weight cancels the clock derivative in the normalized pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

variable {I : Set ℝ} {m : ℝ → ℝ}

def clockTest (F : Shape) (m : ℝ → ℝ) (x : ℝ) :=
  legFactor F (fun s => 2*F.P s x) m

theorem clockTest_cont (hm : SelectedBranch m I) (hf : F.Valid d) (hx : x ∈ levels) :
    ContinuousOn (clockTest F m x) band :=
  hm.cont_factor hf (continuousOn_const.mul (hf.P_cont hx))

theorem cancel_rate (hm : SelectedBranch m I) (hf : F.Valid d) (hv : s ∈ band)
    (f : ℝ → ℝ) (x : ℝ) :
    2*(-(F.P s x ^ 2)*(B x*(-traceValue F f s))) - clampBand (response F f x) s -
      geomDiff F f s * PeriodicFronts.F (m s) * clampBand (clockTest F m x) s = 0 := by
  rw [clampBand_eq _ hv,clampBand_eq _ hv,clockTest,legFactor,Shape.j,response,clockRate]
  have hn := hm.nonzero _ hv
  have hp := B_pos (levels_open (hf.level hv))
  field_simp
  ring

def Coupling.branchError (H : Coupling d) (p g : ℝ → ℝ) (x t : ℝ) :=
  H.remainder t x - H.weightAt (clampBand g) t - H.nD t * H.weightAt (clampBand p) t

theorem Coupling.split_error (H : Coupling d) (p g : ℝ → ℝ) (x t : ℝ) :
    H.branchError p g x t =
      2*(-H.coef t x*(B x*H.nr t)) - H.weightAt (clampBand g) t -
        H.nV t * H.weightAt (clampBand p) t +
        H.nl t * (2*H.press t x - H.weightAt (clampBand p) t*H.vel₂ t) := by
  unfold branchError remainder nD
  ring

namespace Coupling.Good
variable (h₀ : H.Good W V k K ε η) {p : ℝ → ℝ}
include h₀

theorem branch_int (ha : 0 < H.amp) (l r : ℝ) (hx : x ∈ levels)
    (hp : ContinuousOn p band) (hg : ContinuousOn g band) :
    IntegrableOn (H.branchError p g x) (Icc l r) :=
  ((h₀.rem_int ha l r hx).sub
      ((h₀.weight_cont (clampBand_cont hg).continuousOn).continuousOn.integrableOn_compact
        isCompact_Icc)).sub (h₀.weight_int ha (clampBand_cont hp).continuousOn l r)

theorem branch_bound (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ levels)
    (hp : ∀ s, |clampBand p s| ≤ D) (hg : ∀ s, |clampBand g s| ≤ M) :
    |H.branchError p g x t| ≤ remC k K + M + derivC k K * D := by
  unfold branchError weightAt
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (h₀.rem_bound ha t (levels_open hx)) (hg _))) ?_)
  rw [abs_mul]
  exact mul_le_mul (h₀.nD_bound ha t) (hp _) (abs_nonneg _)
    ((abs_nonneg _).trans (h₀.nD_bound ha t))

end Coupling.Good

end Twin

end PeriodicFronts

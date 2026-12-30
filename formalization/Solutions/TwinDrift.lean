module
public import Solutions.TwinShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The integrated error from freezing the normalized density vanishes against each test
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

def Coupling.correction (H : Coupling d) (l r x : ℝ) :=
  ∫ t in Icc l r, H.drift l t x

namespace Coupling.Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem drift_cont (l t : ℝ) (hx : x ∈ openLevels) :
    ContinuousAt (Function.uncurry (H.drift l)) (t,x) := by
  have hb := (joint_weight (t,x)).continuousAt
  have hp := (h₀.diff_cont t hx).div_const H.amp
  have hq := ((h₀.diff_cont l hx).comp (x := (t,x)) (f := fun z : ℝ × ℝ => (l,z.2))
    (continuousAt_const.prodMk continuousAt_snd)).div_const H.amp
  exact (h₀.coef_cont t hx).mul ((hb.mul hp).sub (hb.mul hq))

theorem drift_growth (ha : 0 < H.amp) (l t : ℝ) :
    Growth (H.drift l t) (elliptic k*(1+1)) :=
  ((h₀.density_growth ha t).sub (h₀.density_growth ha l)).scale (h₀.coef_space t)
    fun _ hx => h₀.coef_bound _ (levels_open hx)

theorem correction_growth (ha : 0 < H.amp) (hl : l ≤ r) (hu : r-l ≤ C) :
    Growth (H.correction l r) (elliptic k*(1+1)*C) := by
  refine ⟨integrated_cont (J := H.drift l) (fun t _ hx => h₀.drift_cont l t hx) hl,
    fun x hx => ?_⟩
  apply (Coupling.segment_bound hl (fun t _ => (h₀.drift_growth ha l t).bound x hx)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (h₀.drift_growth ha l l).nonneg) (Green.size_pos hx).le

end Coupling.Good

def Family.correction (A : Family d) (N : ℕ → ℤ) (i : ℕ) :=
  (A.H i).correction (A.start N i) (A.finish N i)

theorem Family.Valid.correction_test (h₀ : A.Valid W V k K) (hs : Station d F)
    (hh : Trace A (A.start N) f) (hg : Growth g D) :
    Tendsto (fun i => bracket g (A.correction N i)) atTop (𝓝 0) := by
  let J := fun i t => bracket g ((A.H i).drift (A.start N i) t)
  have ht (i : ℕ) : A.start N i ≤ A.finish N i := ((h₀.good i).start_lt _).le
  have hu : ∀ i, A.finish N i - A.start N i ≤ 2*W.long := fun i => (h₀.good i).span _
  have hv := integral_short (J := J) ht hu
    (fun S hm => h₀.drift_test hs hh (h₀.during hm) hg)
  exact hv.congr (fun i => (bracket_swap (J := (A.H i).drift (A.start N i)) hg
    (fun t _ hx => (h₀.good i).drift_cont _ t hx)
    ((h₀.good i).drift_growth (h₀.pos i) _) _ _).symm)

end Twin

end PeriodicFronts

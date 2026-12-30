module
public import Solutions.TwinDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weak freezing of the normalized density under bounded time offsets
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

def Coupling.densityMode (H : Coupling d) (t x : ℝ) := B x*H.mode t x

theorem Coupling.Good.density_growth (h₀ : H.Good W V k K ε η)
    (ha : 0 < H.amp) (t : ℝ) : Growth (H.densityMode t) 1 := by
  refine ⟨B_cont.continuousOn.mul ((h₀.mode_smooth t).continuousOn.mono levels_open),
    fun x hx => ?_⟩
  rw [one_mul]
  exact h₀.density_norm ha t hx

theorem Coupling.Good.mode_bound (h₀ : H.Good W V k K ε η) (ha : 0 < H.amp)
    (t : ℝ) (hb : b ∈ levels) (hx : x ∈ Icc 0 b) : |H.mode t x| ≤ Green.major 2 b :=
  ((h₀.green_source ha t).bound (sub_levels hb hx)).trans
    (Green.major_mono (by norm_num) (sub_levels hb hx) hb hx.2)

namespace Family

def delta (A : Family d) (T U : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  (A.H i).densityMode (U i) x - (A.H i).densityMode (T i) x

namespace Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem delta_growth (T U : ℕ → ℝ) (i : ℕ) : Growth (A.delta T U i) (1+1) :=
  ((h₀.good i).density_growth (h₀.pos i) (U i)).sub
    ((h₀.good i).density_growth (h₀.pos i) (T i))

theorem mode_test (hh : Trace A T f) (hu : Offset T U C) (hb : b ∈ levels)
    (hg : ContinuousOn g (Icc 0 b)) :
    Tendsto (fun i => ∫ x in Icc 0 b, g x*((A.H i).mode (U i) x - (A.H i).mode (T i) x))
      atTop (𝓝 0) := by
  refine derivative_test
    (G := fun i x => (A.H i).first (U i) x - (A.H i).first (T i) x)
    (M := Green.major 2 b+Green.major 2 b) hb.1 (fun i => ?_) (fun i x hx => ?_)
    (fun i x hx => ?_) (fun x hx => ?_) hg
  · exact (((h₀.good i).mode_smooth _).continuousOn.sub
      ((h₀.good i).mode_smooth _).continuousOn).mono ((sub_levels hb).trans levels_open)
  · exact (abs_sub _ _).trans (add_le_add
      ((h₀.good i).mode_bound (h₀.pos i) _ hb hx)
      ((h₀.good i).mode_bound (h₀.pos i) _ hb hx))
  · have he := levels_open (sub_levels hb hx)
    exact ((h₀.good i).first_deriv _ he).sub ((h₀.good i).first_deriv _ he)
  have he := ((h₀.freeze_first hh hu) x (sub_levels hb hx)).sub
    (hh.first x (levels_open (sub_levels hb hx)))
  rw [sub_self] at he
  exact he

theorem delta_test (hh : Trace A T f) (hu : Offset T U C) (hg : Growth g D) :
    Tendsto (fun i => bracket g (A.delta T U i)) atTop (𝓝 0) := by
  have hs := h₀.delta_growth T U
  refine cut_limit (G := fun i x => g x*A.delta T U i x)
    (C := D*(1+1)) (fun i => hg.cont.mul (hs i).cont)
    (fun i _ hx => hg.product (hs i) hx) (fun b hb => ?_)
  refine (h₀.mode_test hh hu hb ((hg.cont.mono (sub_levels hb)).mul B_cont.continuousOn)).congr
    fun i => setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
  simp only [delta,densityMode,Pi.mul_apply,← mul_sub,mul_assoc]

end Valid
end Family

end Twin

end PeriodicFronts

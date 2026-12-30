module
public import Solutions.TwinPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial pairing and its stability under convergence of the test function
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

def bracket (g f : ℝ → ℝ) := ∫ x in levels, g x*f x

theorem bracket_comm (f g : ℝ → ℝ) : bracket f g = bracket g f := by
  simp only [bracket,mul_comm]

theorem bracket_congr (h : EqOn f g levels) (u : ℝ → ℝ) : bracket u f = bracket u g :=
  setIntegral_congr_fun measurableSet_Ico fun x hx => congrArg (u x * ·) (h hx)

theorem bracket_scale (f g : ℝ → ℝ) (a : ℝ) :
    bracket f (fun x => a*g x) = a*bracket f g := by
  simp only [bracket,mul_left_comm _ a,integral_const_mul]

theorem bracket_sub (hf : Growth f C) (hg : Growth g D) (hh : Growth h M) :
    bracket f (fun x => g x-h x) = bracket f g - bracket f h := by
  simp only [bracket,mul_sub]
  exact integral_sub (hf.pair_int hg) (hf.pair_int hh)

theorem bracket_add (hf : Growth f C) (hg : Growth g D) (hh : Growth h M) :
    bracket f (fun x => g x+h x) = bracket f g + bracket f h := by
  simp only [bracket,mul_add]
  exact integral_add (hf.pair_int hg) (hf.pair_int hh)

theorem bracket_shift (hf : Growth f C) (hg : Growth g D)
    (hz : (∫ x in levels, f x) = 0) (a : ℝ) :
    bracket f (fun x => g x-a) = bracket f g := by
  rw [bracket_sub hf hg (Growth.const _)]
  simp only [bracket,integral_mul_const,hz,zero_mul,sub_zero]

theorem bracket_small {G J : ℕ → ℝ → ℝ} (hG : ∀ i, Growth (G i) C)
    (hJ : ∀ i, Growth (J i) D) (hl : ∀ x ∈ levels, Tendsto (fun i => G i x) atTop (𝓝 0)) :
    Tendsto (fun i => bracket (G i) (J i)) atTop (𝓝 0) := by
  have ht (x : ℝ) (hx : x ∈ levels) :
      Tendsto (fun i => G i x*J i x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ha := (hl x hx).abs.mul_const (D*Green.size x)
    rw [abs_zero,zero_mul] at ha
    refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) ha
    rw [Function.comp_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left ((hJ i).bound x hx) (abs_nonneg _)
  have hu := dominated (F := fun i x => G i x*J i x) (f := fun _ => 0) (C := C*D)
    (fun i => (hG i).cont.mul (hJ i).cont)
    (fun i _ hx => (hG i).product (hJ i) hx) ht
  rw [integral_zero] at hu
  exact hu

theorem bracket_replace {G J : ℕ → ℝ → ℝ} (hG : ∀ i, Growth (G i) C)
    (hJ : ∀ i, Growth (J i) D) (hf : Growth f M)
    (hl : ∀ x ∈ levels, Tendsto (fun i => G i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => bracket (G i) (J i) - bracket f (J i)) atTop (𝓝 0) := by
  have hu := bracket_small (G := fun i x => G i x-f x) (fun i => (hG i).sub hf) hJ
    (fun x hx => by simpa only [sub_self] using (hl x hx).sub_const (f x))
  refine hu.congr (fun i => ?_)
  rw [bracket_comm,bracket_sub (hJ i) (hG i) hf,bracket_comm (J i),bracket_comm (J i)]

end Twin

end PeriodicFronts

module
public import Solutions.TwinBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exact centered bilinear identity for variance differences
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

def center (R f g : ℝ → ℝ) := (Reset.average R f+Reset.average R g)/Reset.mass R

def centeredTest (R f g : ℝ → ℝ) (x : ℝ) := R x*(f x+g x-center R f g)

theorem centered_growth (hf : Growth f C) (hg : Growth g D) (hc : ContinuousOn R levels)
    (hb : ∀ x ∈ levels, |R x| ≤ M) (hu : |center R f g| ≤ L) :
    Growth (centeredTest R f g) (M*(C+D+L)) :=
  ((hf.add hg).sub (Growth.of_bound continuousOn_const (fun _ _ => hu))).scale hc hb

namespace Weighted
variable (hr : Law d F w v)
include hr

theorem centered_size (hf : Growth f C) (hg : Growth g D) :
    ∃ L, Growth (centeredTest (Reset.ρ F w v) f g) L := by
  obtain ⟨M,hm⟩ := bound hr
  exact ⟨_,centered_growth hf hg hr.rho_cont hm le_rfl⟩

theorem centered_zero (hf : Growth f C) (hg : Growth g D) :
    (∫ x in levels, centeredTest (Reset.ρ F w v) f g x) = 0 := by
  let R := Reset.ρ F w v
  let c := center R f g
  have he : centeredTest R f g = fun x => (R x*f x+R x*g x)-R x*c := by
    ext x
    unfold centeredTest c
    ring
  have h₁ := first_int hr hf
  have h₂ := first_int hr hg
  change (∫ x in levels, centeredTest R f g x) = 0
  rw [he]
  refine (integral_sub (h₁.add h₂) (hr.rho_int.mul_const c)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_mul_const]
  change Reset.average R f + Reset.average R g - Reset.mass R * center R f g = 0
  rw [center,mul_div_cancel₀ _ hr.mass_pos.ne',sub_self]

theorem centered_pair (hf : Growth f C) (hg : Growth g D) :
    bracket (centeredTest (Reset.ρ F w v) f g) (fun x => g x-f x) =
      variance (Reset.ρ F w v) g - variance (Reset.ρ F w v) f := by
  let R := Reset.ρ F w v
  let c := center R f g
  have he : (fun x => centeredTest R f g x * (g x-f x)) =
      fun x => (R x*Green.square g x - R x*Green.square f x) - (R x*g x-R x*f x)*c := by
    ext x
    unfold centeredTest c Green.square
    ring
  have h₁ := (first_int hr hg).sub (first_int hr hf)
  have h₂ := (second_int hr hg).sub (second_int hr hf)
  change bracket (centeredTest R f g) _ = variance R g - variance R f
  rw [bracket,he]
  refine (integral_sub h₂ (h₁.mul_const c)).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_mul_const,integral_sub (first_int hr hg) (first_int hr hf),
    integral_sub (second_int hr hg) (second_int hr hf)]
  change Reset.average R (Green.square g) - Reset.average R (Green.square f) -
    (Reset.average R g - Reset.average R f) * center R f g = _
  unfold variance center
  ring

end Weighted

end Twin

end PeriodicFronts

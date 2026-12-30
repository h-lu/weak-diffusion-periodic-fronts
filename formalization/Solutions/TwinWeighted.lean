module
public import Solutions.TwinGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Convergence of the first and second weighted moments of a trace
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

theorem Growth.pair_limit {G J : ℕ → ℝ → ℝ} (hG : ∀ i, Growth (G i) C)
    (hJ : ∀ i, Growth (J i) D) (hg : ∀ x ∈ levels, Tendsto (fun i => G i x) atTop (𝓝 (g x)))
    (hj : ∀ x ∈ levels, Tendsto (fun i => J i x) atTop (𝓝 (h x))) :
    Tendsto (fun i => ∫ x in levels, G i x * J i x) atTop (𝓝 (∫ x in levels, g x * h x)) :=
  dominated (F := fun i x => G i x*J i x) (C := C*D)
    (fun i => (hG i).cont.mul (hJ i).cont)
    (fun i _ hx => (hG i).product (hJ i) hx) (fun _ hx => (hg _ hx).mul (hj _ hx))

namespace Weighted
variable (hr : Law d F w v)
include hr

theorem bound : ∃ M : ℝ, ∀ x ∈ levels, |Reset.ρ F w v x| ≤ M := by
  obtain ⟨M,_,hm⟩ := hr.rho_bound
  refine ⟨M,fun x hx => ?_⟩
  rw [abs_of_pos (hr.positive hx)]
  exact hm _ hx

theorem first_int (hf : Growth f C) :
    IntegrableOn (fun x => Reset.ρ F w v x * f x) levels := by
  obtain ⟨M,hm⟩ := bound hr
  exact (hf.scale hr.rho_cont hm).int

theorem second_int (hf : Growth f C) :
    IntegrableOn (fun x => Reset.ρ F w v x * Green.square f x) levels := by
  obtain ⟨M,hm⟩ := bound hr
  simp only [Green.square,sq,← mul_assoc]
  exact (hf.scale hr.rho_cont hm).pair_int hf

theorem first_limit {G : ℕ → ℝ → ℝ} (hb : ∀ i, Growth (G i) C)
    (hh : ContinuousLimit levels G f) :
    Tendsto (fun i => Reset.average (Reset.ρ F w v) (G i)) atTop
      (𝓝 (Reset.average (Reset.ρ F w v) f)) := by
  obtain ⟨M,hm⟩ := bound hr
  exact Growth.pair_limit (G := fun _ => Reset.ρ F w v) (g := Reset.ρ F w v)
    (fun _ => Growth.of_bound hr.rho_cont hm) hb (fun _ _ => tendsto_const_nhds)
    (fun _ hx => hh.point hx)

theorem second_limit {G : ℕ → ℝ → ℝ} (hb : ∀ i, Growth (G i) C)
    (hh : ContinuousLimit levels G f) :
    Tendsto (fun i => Reset.average (Reset.ρ F w v) (Green.square (G i))) atTop
      (𝓝 (Reset.average (Reset.ρ F w v) (Green.square f))) := by
  obtain ⟨M,hm⟩ := bound hr
  simp only [Reset.average,Green.square,sq,← mul_assoc]
  exact Growth.pair_limit (G := fun i x => Reset.ρ F w v x*G i x)
    (g := fun x => Reset.ρ F w v x*f x) (fun i => (hb i).scale hr.rho_cont hm) hb
    (fun _ hx => (hh.point hx).const_mul _) (fun _ hx => hh.point hx)

theorem variance_limit {G : ℕ → ℝ → ℝ} (hb : ∀ i, Growth (G i) C)
    (hh : ContinuousLimit levels G f) :
    Tendsto (fun i => variance (Reset.ρ F w v) (G i)) atTop
      (𝓝 (variance (Reset.ρ F w v) f)) :=
  (second_limit hr hb hh).sub (((first_limit hr hb hh).pow 2).div_const _)

end Weighted

end Twin

end PeriodicFronts

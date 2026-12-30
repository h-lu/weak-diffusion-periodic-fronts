module
public import Solutions.TwinRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The clock response determines the constant residual in the fixed-test argument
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

def Family.Response (A : Family d) (N : ℕ → ℤ) (F : Shape) (f w : ℝ → ℝ) : Prop :=
  ∀ x ∈ levels,
    Tendsto (fun i => (A.H i).remTime (A.start N i) (A.finish N i) x) atTop
      (𝓝 (∫ s in band, w s * F.j s * response F f x s))

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem residual_limit (hs : Station d F) (hf : Anchor d w F) (hr : Law d F w v)
    (hh : Trace A (A.start N) f) (he : A.Response N F f w) (hx : x ∈ levels) :
    Tendsto (fun i => A.residual F w N i x) atTop
      (𝓝 (2*F.mean w 0 * Moving.form w (traceValue F f))) := by
  have hu := sample_limit hs.valid hr.speed (h₀.height_growth (A.start N))
    (fun _ hy => hh.height.point (levels_open hy)) hx
  have ht := ((he x hx).sub (hu.const_mul (F.travel w * Reset.factor F w x))).sub
    ((h₀.square_error hs hr.speed N hx).const_mul 2)
  rw [mul_zero,sub_zero,response_identity hs.low hf hr.speed hh.cont hx] at ht
  exact ht.congr fun i => ((h₀.good i).exact_residual hr (h₀.pos i) _ _ hx).symm

theorem weak_of_response (hs : Station d F) (hf : Anchor d w F) (hw : Speed w)
    (hh : Trace A (A.start N) f) (he : A.Response N F f w)
    (hg : Growth g D) (hz : (∫ x in levels, g x) = 0) : A.Weak F w N g := by
  obtain ⟨v,hr⟩ := law hs.low hw hf
  exact h₀.weak_of_residual hr hs hh (fun _ hx => h₀.residual_limit hs hf hr hh he hx) hg hz

end Family.Valid

theorem no_family_of_response (hs : Station d F) (hf : Anchor d w F) (hw : Speed w)
    (he : ∀ (W V : Window) (k K : ℝ) (A : Family d), A.Valid W V k K →
      ∀ (N : ℕ → ℤ) (f : ℝ → ℝ), Trace A (A.start N) f → A.Response N F f w) :
    NoFamily d :=
  no_family_of_tests hs.low hw hf fun W V k K A ha N f hh _ _ hg hz =>
    ha.weak_of_response hs hf hw hh (he W V k K A ha N f hh) hg hz

end Twin

end PeriodicFronts

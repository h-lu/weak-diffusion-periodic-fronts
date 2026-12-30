module
public import Solutions.StripJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform spatial coefficient bounds on nested past intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

open SpaceJet
namespace Interior
variable {ι : Type*} {A B₁ C₁ H₁ F₁ G₁ w₁ : ι → ℝ → ℝ} {D₁ : ℕ → ℝ}


structure Control (D : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ j x, |iteratedDeriv j f x| ≤ D j

theorem through (h : ∀ i, Control D₁ (F₁ i)) (j : ℕ) : Through j F₁ :=
  ⟨fun i => (h i).smooth,fun n _ => Growth.of_le
    (show 0 < |D₁ n|+1 by positivity)
    (fun i x => ((h i).bound n x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))⟩

def output (f g h p u : ℝ → ℝ) (x : ℝ) :=
  f x * deriv (deriv u) x + g x * deriv u x + h x*u x + p x

theorem rate_eq (A B₁ C₁ H₁ F₁ : ι → ℝ → ℝ) (i : ι) :
    rate A B₁ C₁ H₁ F₁ i = output (A i) (B₁ i) (C₁ i) (H₁ i) (F₁ i) := by
  rw [rate,dx_succ 1]
  simp only [Pi.add_apply,Pi.mul_apply,dx_one]
  rfl

def Left (f : ST) (g : ℝ → ℝ) (t : ℝ) :=
  ∀ n x, HasDerivWithinAt (fun r => dx n f r x) (iteratedDeriv n g x) (Iic t) t

structure Slab (a : ℝ) (D : ℕ → ℝ) where
  l : ℝ
  r : ℝ
  A : ST
  B₁ : ST
  C₁ : ST
  H₁ : ST
  u : ST
  amp : ∀ t ∈ Icc l r, ∀ x, |u t x| ≤ 1
  smooth : Smooth u
  joint : ∀ n, Continuous (Function.uncurry (dx n u))
  elliptic : ∀ t ∈ Icc l r, ∀ x, a ≤ A t x
  controls : ∀ t ∈ Icc l r, Control D (A t) ∧ Control D (B₁ t) ∧
    Control D (C₁ t) ∧ Control D (H₁ t)
  time : ∀ t ∈ Ioc l r, Left u (output (A t) (B₁ t) (C₁ t) (H₁ t) (u t)) t

structure Index (a : ℝ) (D : ℕ → ℝ) (V : ℝ) where
  slab : Slab a D
  t : ℝ
  mem : t ∈ Icc (slab.l+V) slab.r

def select (p : Slab a D₁ → ST) (i : Index a D₁ V) := p i.slab i.t

theorem Index.strip (i : Index a D₁ V) (hv : 0 ≤ V) :
    i.t ∈ Icc i.slab.l i.slab.r :=
  ⟨(le_add_of_nonneg_right hv).trans i.mem.1,i.mem.2⟩

abbrev values (a : ℝ) (D : ℕ → ℝ) (V : ℝ) := select (V := V) (a := a) (D₁ := D) Slab.u

theorem shorten (hf : Through N (values a D₁ V)) (h : V ≤ M) :
    Through N (values a D₁ M) := by
  refine ⟨fun i => i.slab.smooth _,fun j hj => ?_⟩
  obtain ⟨C,hC,he⟩ := hf.bound j hj
  exact ⟨C,hC,fun i => he ⟨i.slab,i.t,⟨(add_le_add_right h _).trans i.mem.1,i.mem.2⟩⟩⟩


end Interior

end PastFlow

end Attract

end PeriodicFronts

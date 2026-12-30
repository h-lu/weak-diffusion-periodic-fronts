module
public import Solutions.TrialSaddle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction of the entropy derivative to fixed graph and fixed lower pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def edgeRate (d : ℝ) (f : Shape) (w : ℝ → ℝ) (c p : ℝ) :=
  ∫ q in c..p, optRate d f w q 1

def restSpeed (d : ℝ) (f : Shape) (w : ℝ → ℝ) (P : ℝ → ℝ) (y : ℝ) :=
  restRate d f w y (P y) * deriv P y

def payoffRate (d : ℝ) (f : Shape) (w : ℝ → ℝ) (c : ℝ) (P : ℝ → ℝ) :=
  edgeRate d f w c (P 0) + ∫ y in levels, restSpeed d f w P y

def saddleRate (d : ℝ) (G : ℝ → Shape) (w : ℝ → ℝ) (t : ℝ) (e : ℝ × ℝ) :=
  payoffRate d (path G t) w e.1 (press (path G e.2) w)

def parameters (a b : ℝ) := Icc a b ×ˢ (univ : Set ℝ)

theorem H_deriv_of_saddle (Γ : Frame d a b C w G) (h : SampleLimit A W k M G)
    (hd : ∀ t, ∀ e ∈ parameters a b,
      HasDerivAt (fun u => saddle d G w u e) (saddleRate d G w t e) t)
    (hc : ContinuousOn (Function.uncurry (saddleRate d G w)) (univ ×ˢ parameters a b)) (t : ℝ) :
    HasDerivAt (fun u => (along d G w u).H)
      (payoffRate d (path G t) w (centerAt d G w t) (press (path G t) w)) t := by
  have hz : Continuous (centerAt d G w) := Curve.center_cont Γ.near (path_curve h Γ.speed)
  have hh {Z : ℝ → ℝ × ℝ} := moving_quotient (Z := Z) (F := saddle d G w) (D := saddleRate d G w) (t := t)
    (I := univ) (S := parameters a b) univ_mem ordConnected_univ (fun u _ => hd u) hc
  exact squeeze_deriv (L := fun u =>
      saddle d G w u (centerAt d G w u,t) - saddle d G w t (centerAt d G w u,t))
    (U := fun u =>
      saddle d G w u (centerAt d G w t,u) - saddle d G w t (centerAt d G w t,u))
    (Eventually.of_forall (saddle_increment Γ t))
    (hh (Z := fun u => (centerAt d G w u,t)) (hz.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨Γ.center_mem _,mem_univ _⟩))
    (hh (Z := fun u => (centerAt d G w t,u)) (continuous_const.prodMk continuous_id').continuousOn
      (fun _ _ => ⟨Γ.center_mem _,mem_univ _⟩))

end TrialFlow

end PeriodicFronts

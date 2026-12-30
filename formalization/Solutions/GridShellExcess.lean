module
public import Solutions.GridShellSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The scaled affine estimate for excess mass near the crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {s₀ t₀ j₀ : ℕ}
variable {m₀ c₀ q₀ x₀ l₀ : ℕ}

def Frame.free (S : Frame) := frac 47809 100000 * S.reach

theorem Inside.free (h : Inside d f S) :
    Hit S.free (Sweep.reach f-JointMass.tariff f) := by
  have ht := (fraction 47809 100000).mul h.reach
  norm_num only [Nat.cast_ofNat] at ht
  exact ht.replace (by unfold JointMass.tariff; ring)

structure ShellData where
  shell : ShellTest
  excess : ℕ
  correction : ℕ
  large : ℕ
  small : ℕ

def ShellData.linearOK (K : ShellData) (S : Frame) : Bool :=
  let q := atGrid K.shell.price
  let m := atGrid K.shell.density
  let u := atGrid K.excess
  let v := atGrid K.correction
  (q*S.ceiling).le (u+S.cap) &&
    u.le (2*(1+S.crossing)*(v+q*S.free)) &&
    (u+v*S.radius).le (m*atGrid K.large) &&
    S.cap.le (2*(m*atGrid K.small))

variable {K : ShellData}

theorem linear_ok (h : Inside d f S) (hn : Near d) (hf : f.Valid d)
    (hc : K.linearOK S = true) :
    (∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ val K.shell.price*Ceiling.scaled d ≤ u+capLength d ∧
      u ≤ 2*(1+f.z sLow)*(v+val K.shell.price*(Sweep.reach f-JointMass.tariff f)) ∧
      u+v*(1-f.z sLow) ≤ val K.shell.density*val K.large) ∧
    capLength d ≤ 2*(val K.shell.density*val K.small) := by
  simp only [ShellData.linearOK,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hc
  have hu := grid K.excess
  have hv := grid K.correction
  have hq := grid K.shell.price
  have hm := grid K.shell.density
  exact ⟨⟨_,_,hu.nn,hv.nn,(hq.mul (h.ceiling hn)).le (hu.add h.cap) h₁,
    hu.le (((numeral 2).mul (exact_one.add (h.crossing hf))).mul
      (hv.add (hq.mul h.free))) h₂,(hu.add (hv.mul h.radius)).le (hm.mul (grid K.large)) h₃⟩,
    h.cap.le ((numeral 2).mul (hm.mul (grid K.small))) h₄⟩

end Grid

end PeriodicFronts

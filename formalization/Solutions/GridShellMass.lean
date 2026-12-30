module
public import Solutions.GridRadialSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The mass test at a pressure inversely proportional to the radius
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

def Frame.shellScale (S : Frame) (q : ℕ) := downMul q S.reach.lo

def Frame.scaledMassOK (S : Frame) (q : ℕ) : Bool :=
  let s := S.shellScale q
  let r := S.cap.hi
  let D := (2-S.cap)*(2-S.cap)
  decide (0 < q ∧ 0 < s ∧ 0 < r) &&
    (massLog r / atGrid r).signed.le
      ((atGrid q*ratioRange/D).signed+(atGrid s).lowerPoly.radial S.cap)

theorem Inside.shell_mass (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hc : S.scaledMassOK q₀ = true) :
    TrialFlow.mass f w (val q₀/capLength d) (capLength d) ≤ Plan.gap d := by
  simp only [Frame.scaledMassOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hq,hs,hr⟩,he⟩ := hc
  have hd := h.cap.twice_sub h.cap_le
  have hl := (mass_log h.cap_le).div (grid S.cap.hi) hr
  have hu := ((grid q₀).mul ratio_hit).div hd.sq (denom_pos h.cap_le)
  have hv := (grid (S.shellScale q₀)).saving h.cap
  exact ScaledTail.cap_mass hn hf hw (pos hq) (pos hs)
    (mul_low le_rfl h.reach.1) h.cap.2 (closed h.cap_le).2
    (hl.signed.le (hu.signed.add hv) he)

def factorBand : Band := frac 548 525

theorem factor_hit : Hit factorBand ShellBound.factor := by
  have ht := fraction 548 525
  norm_num only [Nat.cast_ofNat] at ht
  exact ht

end Grid

end PeriodicFronts

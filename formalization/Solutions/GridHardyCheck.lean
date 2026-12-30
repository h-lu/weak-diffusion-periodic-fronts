module
public import Solutions.GridHardyFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Verifying a rational family of Hardy potentials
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
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}

theorem Potential.fit (h : V₀.ok = true) :
    FamilyFit (val V₀.ratio) (val V₀.rate) (val V₀.mass) (val V₀.bend) (val V₀.gain) := by
  simp only [Potential.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hτ,ha⟩,he⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  have hm := grid V₀.mass
  have hk := grid V₀.gain
  have hr := grid V₀.ratio
  have ht := grid V₀.rate
  have hw := grid V₀.bend
  have hb := (closed ha).2
  have hu := ((numeral 2).mul hm).mul (exact_one.sub hw hb)
  have hv := ht.mul hm.sq
  have hs := hw.sub hw.sq (by rw [sq]; exact mul_le_of_le_one_right hw.nn hb)
  have hj := (((numeral 2).mul hm).mul hw).mul ht
  have hy := ht.mul hw.sq
  have hp := exact_one.add ((numeral 2).mul hr)
  have hq := (numeral 2).add hr
  have hx := exact_one.add hr
  exact ⟨one.ge.trans (mono hl),closed hτ,hm.nn,(ht.mul hm).le (numeral 2) he,hk.nn,
    hk.le (hr.mul hu) h₁,
    dominates (hp.mul hv) ((hp.mul hu).add (hr.mul hj)) (hr.mul hs)
      ((numeral 3).mul hk) h₂,
    dominates (hq.mul hv) ((hq.mul hu).add (hx.mul hj)) ((hx.mul hs).add (hr.mul hy))
      ((numeral 3).mul hk) h₃,
    dominates hv (hu.add hj) (hs.add hy) hk h₄⟩

end Grid

end PeriodicFronts

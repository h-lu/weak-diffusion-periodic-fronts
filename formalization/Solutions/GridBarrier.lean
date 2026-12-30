module
public import Solutions.GridUpperStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A width barrier from the exterior mass polynomial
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
variable {I : RateTest}

def Frame.barrier (S : Frame) (j i : ℕ) :=
  decide (S.cap.hi ≤ i) || (decide (i ≤ base) &&
    (atGrid j*S.gap+S.radius.scale 1 2).signed.le
      ((atGrid (upMul j S.reach.hi)).outerLo i))

theorem Inside.barrier (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (he : S.barrier j i = true) (hx : x ∈ Ico (f.z sLow) 1)
    (hp : press f w x < val j) :
    CutCost.outerWidth d f w x ≤ val i := by
  have hm := CutCost.width_mem hn hf hw hx
  simp only [Frame.barrier,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with hi|⟨hi,ht⟩
  · exact hm.2.2.trans (h.cap.upper hi)
  have ha := (grid j).mul (h.gap hn)
  have hb := h.radius.quot 2
  rw [Nat.cast_ofNat] at hb
  have hc := (ha.add hb).signed.le ((grid _).outerLo hi) ht
  by_contra! hh
  have hs := press_pos hf hw (outer_mem hf hx)
  have hu := MassDistance.outer_floor hf hw hs (mul_high (Sweep.reach_pos hf).le hp.le h.reach.2)
    (closed hi) ⟨hm.1.le,hm.2.2.trans (cap_spec hn).1.2.le⟩ hh.le
  have hv := hc.trans (hu.trans (UpperPrice.outer_price hn hf hw hx))
  linarith only [hv,hx.1,mul_lt_mul_of_pos_right hp hn.1]

end Grid

end PeriodicFronts

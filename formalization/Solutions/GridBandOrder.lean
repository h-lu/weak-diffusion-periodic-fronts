module
public import Solutions.GridBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Clipping, interval endpoints and comparisons
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

def Band.small (P Q : Band) : Band := ⟨min P.lo Q.lo,min P.hi Q.hi⟩
def Band.large (P Q : Band) : Band := ⟨max P.lo Q.lo,max P.hi Q.hi⟩

theorem Hit.clip (hp : Hit P x) (hq : Hit Q y) :
    Hit (P-Q) (max (x-y) 0) := by
  change val (P.lo-Q.hi) ≤ _ ∧ _ ≤ val (P.hi-Q.lo)
  rw [sub_eq,sub_eq]
  exact ⟨max_le_max (sub_le_sub hp.1 hq.2) le_rfl,max_le_max (sub_le_sub hp.2 hq.1) le_rfl⟩

theorem Hit.sub (hp : Hit P x) (hq : Hit Q y) (h : y ≤ x) :
    Hit (P-Q) (x-y) := by
  simpa only [max_eq_left (sub_nonneg.mpr h)] using hp.clip hq

theorem Hit.small (hp : Hit P x) (hq : Hit Q y) :
    Hit (P.small Q) (min x y) :=
  ⟨(min_eq _ _).trans_le (min_le_min hp.1 hq.1),
    (min_le_min hp.2 hq.2).trans_eq (min_eq _ _).symm⟩

theorem Hit.large (hp : Hit P x) (hq : Hit Q y) :
    Hit (P.large Q) (max x y) :=
  ⟨(max_eq _ _).trans_le (max_le_max hp.1 hq.1),
    (max_le_max hp.2 hq.2).trans_eq (max_eq _ _).symm⟩

theorem Hit.interval (h : Hit P x) : x ∈ Icc (val P.lo) (val P.hi) := h

theorem Hit.widen (hp : Hit P x) (h₁ : i ≤ P.lo) (h₂ : P.hi ≤ j) : Hit ⟨i,j⟩ x :=
  ⟨(mono h₁).trans hp.1,hp.2.trans (mono h₂)⟩

theorem Hit.replace (hp : Hit P x) (he : x = y) : Hit P y := he ▸ hp

theorem Hit.ok (hp : Hit P x) : P.lo ≤ P.hi := reflect (hp.1.trans hp.2)

theorem Hit.lower (hp : Hit P x) (hi : i ≤ P.lo) : val i ≤ x := (mono hi).trans hp.1

theorem Hit.upper (hp : Hit P x) (hi : P.hi ≤ i) : x ≤ val i := hp.2.trans (mono hi)

end Grid

end PeriodicFronts

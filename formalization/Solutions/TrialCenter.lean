module
public import Solutions.TrialBetween
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Existence and uniqueness of the comparison pressure at displaced mass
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


def center (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  Function.invFunOn (amount f w (gap d)) (Ioi 0) (scaledMass d)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem center_in (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ y ∈ levels, press f w y ∈ Icc a b) :
    center d f w ∈ Icc a b ∧ amount f w (gap d) (center d f w) = scaledMass d := by
  have h := amount_anti hf hw hn.1
  have hab := (hs 0 zero_level).1.trans (hs 0 zero_level).2
  have h₁ := (compare_low hf hw hn ha fun _ hy => (hs _ hy).1).2
  have h₂ := (compare_high hf hw hn hb fun _ hy => (hs _ hy).2).2
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc' hab
    ((amount_cont hf hw hn.1).mono (fun _ hu => ha.trans_le hu.1))
    (show scaledMass d ∈ Icc _ _ from ⟨h₂,h₁⟩)
  have hm := ha.trans_le hp.1
  have hh : center d f w = p := by
    unfold center
    rw [← he]
    exact h.injOn.leftInvOn_invFunOn hm
  exact hh.symm ▸ show p ∈ Icc a b ∧ amount f w (gap d) p = scaledMass d from ⟨hp,he⟩

theorem center_spec :
    0 < center d f w ∧ amount f w (gap d) (center d f w) = scaledMass d := by
  obtain ⟨a,b,ha,hb,h⟩ := bracket hf hw
  have hi := center_in hn hf hw ha hb h
  exact ⟨ha.trans_le hi.1.1,hi.2⟩

theorem center_pos : 0 < center d f w := (center_spec hn hf hw).1

theorem center_cross : cross f w (gap d) (center d f w) ∈ Ioo (0:ℝ) 1 := by
  have he := (center_spec hn hf hw).2
  refine ⟨?_,(cross_mem hf hw hn.1 (center_pos hn hf hw)).2⟩
  by_contra! h
  rw [amount,content_neg_side _ _ _ h] at he
  exact (scaled_pos hn).not_ge (he.symm.trans_le h)

theorem center_mass :
    (∫ x in Ico 0 (cross f w (gap d) (center d f w)), velocity f w x (center d f w)) =
      scaledMass d := by
  rw [← content_pos_side _ _ _ (center_cross hn hf hw).1.le]
  exact (center_spec hn hf hw).2

theorem center_unique (hp : 0 < p) (hz : 0 ≤ cross f w (gap d) p)
    (he : (∫ x in Ico 0 (cross f w (gap d) p), velocity f w x p) = scaledMass d) :
    p = center d f w := by
  apply (amount_anti hf hw hn.1).injOn hp (center_pos hn hf hw)
  rw [(center_spec hn hf hw).2,amount,content_pos_side _ _ _ hz,he]

omit hf hw in
theorem Curve.center_cont (h : Curve d w G) :
    Continuous (fun t => center d (G t) w) := by
  refine continuousOn_univ.mp (cont_anti_root (F := fun t => amount (G t) w (gap d))
    (R := fun _ => scaledMass d) isOpen_Ioi continuousOn_const
    (fun _ _ => amount_anti (h.valid _) h.speed hn.1)
    (fun p hp => ?_) (fun _ _ => center_spec hn (h.valid _) h.speed))
  exact h.amount_cont (L := id) (P := fun _ => p) hn.1 continuousOn_id continuousOn_const
    (fun _ _ => hp)

end TrialFlow

end PeriodicFronts

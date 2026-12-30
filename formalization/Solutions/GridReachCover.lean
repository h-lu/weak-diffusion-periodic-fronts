module
public import Solutions.GridReachEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Attaching a displacement interval to each pair of radii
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

def Frame.reachOK (S : Frame) :=
  decide (S.cap.hi ≤ base) &&
    lowerCheck S.mass.lo S.crossing.lo S.reach.lo &&
    upperCheck S.mass.hi S.reach.hi

def Excluded (S : Frame) := ∀ ⦃d w G⦄,
  Recur.Peak d w G → Inside d (G 0) S → False

def EmptyPair (P Q : Band) := ∀ ⦃d w G⦄,
  Recur.Peak d w G → Hit P (capLength d) → Hit Q (1-(G 0).z sLow) → False

theorem bounded_reach (hn : Near d) (hf : f.Valid d) (hc : Hit S.cap (capLength d))
    (hr : Hit S.radius (1-f.z sLow)) (h : S.reachOK = true) : Inside d f S := by
  simp only [Frame.reachOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hi,hl⟩,hu⟩ := h
  have hz := hr.complement (sub_le_self _ (hf.level low_band).1)
  rw [sub_sub_cancel] at hz
  have hm := scaled_pos hn
  have he := Observation.balance hn
  have ha := (ratio_hit.sub (gap_hit hn hc hi) (by linarith only [he,hm])).quot 4
  norm_num only [Nat.cast_ofNat] at ha
  have hb : Hit S.mass (scaledMass d) := ha.replace (by linarith only [he])
  exact ⟨hc,hr,⟨lower_checked hn hf hb.1 hz.1 hl,upper_checked hn hf hb.2 hu⟩,hi⟩

theorem Excluded.pair (hs : Excluded S) (h : S.reachOK = true) :
    EmptyPair S.cap S.radius := by
  intro d w G hp hc hr
  exact hs hp (bounded_reach hp.near (hp.occurs.1 0) hc hr h)

theorem Hit.split (h : Hit ⟨i,j⟩ x) (n : ℕ) :
    Hit ⟨i,n⟩ x ∨ Hit ⟨n,j⟩ x := by
  rcases le_total x (val n) with ht|ht
  · exact Or.inl ⟨h.1,ht⟩
  exact Or.inr ⟨ht,h.2⟩

theorem join_reach (ha : Excluded ⟨P,Q,⟨i,n⟩⟩) (hb : Excluded ⟨P,Q,⟨n,j⟩⟩) :
    Excluded ⟨P,Q,⟨i,j⟩⟩ := by
  intro d w G hp h
  rcases Hit.split h.reach n with hi|hj
  · exact ha hp ⟨h.cap,h.radius,hi,h.cap_le⟩
  exact hb hp ⟨h.cap,h.radius,hj,h.cap_le⟩

end Grid

end PeriodicFronts

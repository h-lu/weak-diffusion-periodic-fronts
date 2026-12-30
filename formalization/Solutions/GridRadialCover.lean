module
public import Solutions.GridPeakRadii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Covering the cap and crossing radii by closed intervals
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

def EmptyCap (P : Band) := ∀ ⦃d w G⦄,
  Recur.Peak d w G → Hit P (capLength d) → False

def validStart (P : Band) (i : ℕ) :=
  let g := (gapRange P).lo
  decide (P.hi ≤ base) && (decide (i ≤ point 1) ||
    ((frac 253 100 + frac 9 10*atGrid g)*atGrid i).le (atGrid g))

theorem radius_start (hp : Recur.Peak d w G) (hc : Hit P (capLength d))
    (h : validStart P i = true) : val i ≤ 1-(G 0).z sLow := by
  simp only [validStart,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨hi,hh⟩ := h
  rcases hh with he|he
  · exact (mono he).trans (peak_radii hp).2.1
  let g := (gapRange P).lo
  have hl : val g ≤ gap d := (gap_hit hp.near hc hi).1
  have ht := ((((fraction 253 100).add ((fraction 9 10).mul (grid g))).mul (grid i))).le
    (grid g) he
  norm_num only [Nat.cast_ofNat] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 253/100+9/10*val g by
    have := nn g; positivity)
  linarith only [ht,peak_gap hp,mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 1-9/10*(1-(G 0).z sLow) by
      linarith only [((hp.occurs.1 0).level low_band).1])]

theorem EmptyPair.close (h : EmptyPair P ⟨i,min P.hi (point 90000)⟩)
    (hi : validStart P i = true) : EmptyCap P := by
  intro d w G hp hc
  refine h hp hc ⟨radius_start hp hc hi,?_⟩
  change _ ≤ val (min P.hi (point 90000))
  rw [min_eq]
  exact le_min ((cap_exterior hp.near (hp.occurs.1 0)).trans hc.2) (peak_radii hp).2.2

theorem join_radius (ha : EmptyPair P ⟨i,n⟩) (hb : EmptyPair P ⟨n,j⟩) :
    EmptyPair P ⟨i,j⟩ := by
  intro d w G hp hc hr
  exact (hr.split n).elim (ha hp hc) (hb hp hc)

theorem join_cap (ha : EmptyCap ⟨i,n⟩) (hb : EmptyCap ⟨n,j⟩) :
    EmptyCap ⟨i,j⟩ := by
  intro d w G hp hc
  exact (hc.split n).elim (ha hp) (hb hp)

theorem finish_caps (h : EmptyCap ⟨point 1,point 99000⟩) : Classification ∧ Stability :=
  Recur.reduce_to_peaks fun _ _ _ hp => h hp (peak_radii hp).1

end Grid

end PeriodicFronts

module
public import Solutions.GridRadialCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Extrema of signed expressions with a common offset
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
variable {U V : Signed}

def Signed.small (U V : Signed) : Signed :=
  ⟨(U.plus+V.minus).small (V.plus+U.minus),U.minus+V.minus⟩

def Signed.large (U V : Signed) : Signed :=
  ⟨(U.plus+V.minus).large (V.plus+U.minus),U.minus+V.minus⟩

theorem Covers.small (hu : Covers U x) (hv : Covers V y) :
    Covers (U.small V) (min x y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  obtain ⟨s,t,hc,hd,rfl⟩ := hv
  refine ⟨_,_,(ha.add hd).small (hc.add hb),hb.add hd,?_⟩
  rcases le_total (u-v) (s-t) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith only [h] : u+t ≤ s+v)]
    ring
  rw [min_eq_right h,min_eq_right (by linarith only [h] : s+v ≤ u+t)]
  ring

theorem Covers.large (hu : Covers U x) (hv : Covers V y) :
    Covers (U.large V) (max x y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  obtain ⟨s,t,hc,hd,rfl⟩ := hv
  refine ⟨_,_,(ha.add hd).large (hc.add hb),hb.add hd,?_⟩
  rcases le_total (u-v) (s-t) with h|h
  · rw [max_eq_right h,max_eq_right (by linarith only [h] : u+t ≤ s+v)]
    ring
  rw [max_eq_left h,max_eq_left (by linarith only [h] : s+v ≤ u+t)]
  ring

theorem Covers.lower (hu : Covers U x) (hp : Hit P y)
    (h : P.hi + U.minus.hi ≤ U.plus.lo) : y ≤ x := by
  obtain ⟨u,v,ha,hb,rfl⟩ := hu
  exact le_sub_iff_add_le.mpr ((hp.add hb).2.trans (ha.lower h))

theorem Covers.upper_grid (hu : Covers U x) (h : U.plus.hi ≤ i + U.minus.lo) : x ≤ val i :=
  hu.upper (grid i) h

theorem Covers.lower_grid (hu : Covers U x) (h : i + U.minus.hi ≤ U.plus.lo) : val i ≤ x :=
  hu.lower (grid i) h

end Grid

end PeriodicFronts

module
public import Solutions.GridRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The three geometric coordinates and their derived intervals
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

structure Frame where
  cap : Band
  radius : Band
  reach : Band

def Frame.gap (S : Frame) := gapRange S.cap
def Frame.mass (S : Frame) := (ratioRange-S.gap).scale 1 4
def Frame.ceiling (S : Frame) := frac 4 3 + frac 2 3*(ratioRange+S.gap)
def Frame.crossing (S : Frame) := S.radius.complement
def Frame.tariff (S : Frame) := frac 52191 100000*S.reach
def Frame.reserve (S : Frame) := S.gap + S.tariff*(S.cap*S.cap)

structure Inside (d : ℝ) (f : Shape) (S : Frame) : Prop where
  cap : Hit S.cap (capLength d)
  radius : Hit S.radius (1-f.z sLow)
  reach : Hit S.reach (Sweep.reach f)
  cap_le : S.cap.hi ≤ base

variable {S : Frame}
variable (h : Inside d f S) (hn : Near d)
include h

theorem Inside.crossing (hf : f.Valid d) : Hit S.crossing (f.z sLow) := by
  have hx := h.radius.complement (sub_le_self _ (hf.level low_band).1)
  rwa [sub_sub_cancel] at hx

theorem Inside.tariff : Hit S.tariff (JointMass.tariff f) := by
  have he := (fraction 52191 100000).mul h.reach
  norm_num only [Nat.cast_ofNat] at he
  exact he

include hn

theorem Inside.gap : Hit S.gap (Plan.gap d) := gap_hit hn h.cap h.cap_le

theorem Inside.mass : Hit S.mass (scaledMass d) := by
  have he := Observation.balance hn
  have hm := scaled_pos hn
  have hh := (ratio_hit.sub (h.gap hn) (by linarith only [he,hm])).quot 4
  norm_num only [Nat.cast_ofNat] at hh
  exact hh.replace (by linarith only [he])

theorem Inside.ceiling : Hit S.ceiling (Ceiling.scaled d) := by
  have he := (fraction 4 3).add ((fraction 2 3).mul (ratio_hit.add (h.gap hn)))
  norm_num only [Nat.cast_ofNat] at he
  exact he.replace (Observation.ceiling hn).symm

theorem Inside.reserve : Hit S.reserve (UpperPrice.reserve d f) :=
  (h.gap hn).add (h.tariff.mul h.cap.sq)

end Grid

end PeriodicFronts

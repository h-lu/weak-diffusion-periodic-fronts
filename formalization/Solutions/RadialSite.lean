module
public import Solutions.RadialReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform positive lower bound for the translated velocity in either comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

structure Site (d k M : ℝ) (w : ℝ → ℝ) (f g : Shape) (x m : ℝ) : Prop where
  ref : Reference d k M w f
  other : Readout d k M g
  inside : x ∈ radii
  bound : |m| ≤ shiftCap k M
  lower : ∀ s ∈ band, k/2 ≤ B x * target f g x m s

theorem Slide.forward (p : Slide k M δ g f x m) (h : Reference d k M w f)
    (hg : Readout d k M g) (hδ : 0 < δ) : Site d k M w f g x m := by
  have hx := p.peak.level
  refine ⟨h,hg,p.peak.inside hg.regular h.read.regular hδ,p.bound,fun s hs => ?_⟩
  exact (half_le_self h.pos.le).trans (((h.read.read _ hs).slope x hx).1.trans
    (mul_le_mul_of_nonneg_left (p.upper.velocity hs x) (B_pos (levels_open hx)).le))

theorem Slide.backward (p : Slide k M δ f g x m) (h : Reference d k M w f)
    (hg : Readout d k M g) (hδ : 0 < δ)
    (hs : δ*(1+allowance k) ≤ k/2) : Site d k M w f g x (-m) := by
  have hx := p.peak.level
  refine ⟨h,hg,p.peak.inside h.read.regular hg.regular hδ,by rw [abs_neg]; exact p.bound,
    fun s hb => ?_⟩
  have hp := (p.control h.read.regular hg.regular hδ).1
  have he : g.vel s x - k/2 ≤ target f g x (-m) s := by
    unfold Shape.vel target velocity
    linarith only [hp,hs,mul_le_mul_of_nonneg_left (push_low k hx) hδ.le]
  have hv : k ≤ B x * g.vel s x := ((hg.read s hb).slope x hx).1
  linarith only [hv,mul_le_mul_of_nonneg_left he (B_pos (levels_open hx)).le,
    mul_le_mul_of_nonneg_right (B_le_one x) h.pos.le]

namespace Site
variable (p : Site d k M w f g x m)
include p

theorem level : x ∈ levels := inc p.inside
theorem bpos : 0 < B x := B_pos (levels_open p.level)
theorem valid : g.Valid d := p.other.valid
theorem pos (hs : s ∈ band) : 0 < target f g x m s :=
  pos_of_mul_pos_right ((half_pos p.ref.pos).trans_le (p.lower s hs)) p.bpos.le
theorem domain : admissible g (f.u x+m) := p.pos low_band
theorem real_range (hs : s ∈ band) : B x * g.vel s x ∈ Icc k M :=
  (p.other.read _ hs).slope _ p.level

theorem scaled_range (hs : s ∈ band) :
    B x * target f g x m s ∈ Icc (k/2) (M + clearance k M) := by
  have hu := (abs_le.mp (p.ref.target_range (x := x) p.other p.bound hs low_band)).2
  have hv : B x * f.vel sLow x ≤ M := ((p.ref.read.read _ low_band).slope _ p.level).2
  refine ⟨p.lower _ hs,?_⟩
  linarith only [hv,mul_le_mul_of_nonneg_left hu p.bpos.le,
    mul_le_mul_of_nonneg_right (B_le_one x) p.ref.clear.le]

end Site

end Radial

end PeriodicFronts

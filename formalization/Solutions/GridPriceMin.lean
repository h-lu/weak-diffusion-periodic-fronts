module
public import Solutions.GridProjectFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The lower pressure bound from the ceiling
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

def Frame.minimum (S : Frame) := downDiv base S.ceiling.hi

theorem Inside.minimum (h : Inside d f S) (hn : Near d) :
    val S.minimum ≤ 1/Ceiling.scaled d :=
  div_low (Ceiling.scaled_pos hn.low) one.le (h.ceiling hn).2

theorem Inside.pressure (h : Inside d (G 0) S) (hp : Recur.Peak d w G)
    (hx : x ∈ levels) : (S.price S.minimum).Bounds (G 0) (press (G 0) w x) :=
  h.price ((h.minimum hp.near).trans (Ceiling.scaled_pressure hp.occurs hp.near.low
    hp.speed 0 hx).le)

theorem Inside.projection (h : Inside d (G 0) S) (hp : Recur.Peak d w G) :
    (S.price S.minimum).Bounds (G 0) (TrialFlow.project d (G 0) w) := by
  have hf := hp.occurs.1 0
  obtain ⟨y,hy,he⟩ := (project_spec (d := d) hf hp.speed).1
  have hb := h.pressure hp (short_closed (hf.level low_band) hy)
  exact he ▸ hb

theorem Inside.scales (h : Inside d (G 0) S) (hp : Recur.Peak d w G)
    (ho : L.Bounds (G 0) (TrialFlow.project d (G 0) w))
    (hi : i ≤ L.scaled) (hj : j ≤ (S.price S.minimum).scaled) :
    ResponseLine.Scales d (G 0) w (val i) (val j) := by
  refine ⟨(mono hi).trans ho.2,fun y hy => ?_⟩
  exact (mono hj).trans (h.pressure hp (short ((hp.occurs.1 0).level low_band) hy)).2

theorem quadratic_ends (hb : 0 ≤ b) (hx : x ∈ Icc l r)
    (hl : a + b*l^2 ≤ l) (hr : a + b*r^2 ≤ r) :
    a + b*x^2 ≤ x := by
  rcases le_total (b*(l+x)) 1 with ht|ht
  · linarith only [hl,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ht)]
  · have hu := ht.trans (mul_le_mul_of_nonneg_left
      (add_le_add hx.1 hx.2) hb)
    linarith only [hr,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hu)]

end Grid

end PeriodicFronts

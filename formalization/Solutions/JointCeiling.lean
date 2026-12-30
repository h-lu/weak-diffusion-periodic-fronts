module
public import Solutions.JointIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common bound for the three simultaneous costs at any realized time
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem density_weight (hf : f.Valid d) (hx : x ∈ levels) :
    (1+x) * density f x ≤ B x * (f.vel sHigh x / Cubic.width) := by
  have he : f.vel sHigh x / Cubic.width = low f x + Sweep.reach f := by
    rw [low,Sweep.reach,disp,← add_div]
    change f.vel sHigh x / width = _
    unfold Shape.vel
    ring
  have hu : tariff f ≤ Sweep.reach f := by
    unfold tariff
    linarith only [Sweep.reach_pos hf]
  rw [he,density,← mul_assoc,mul_comm (1+x),← Green.B_split]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (B_pos (levels_open hx)).le

variable (hn : Near d) (hw : Speed w) (ho : Occurs d G)
include hn hw ho

theorem density_ceiling (t : ℝ) (hx : x ∈ levels) :
    (1+x) * density (G t) x ≤ Ceiling.scaled d := by
  obtain ⟨_,_,_,h⟩ := Ceiling.massceil hn hw ho
  exact (density_weight (ho.1 t) hx).trans ((h t).2.2 x hx).1

theorem uniform_bound (t : ℝ) (hx : x ∈ Ico ((G t).z sLow) 1) :
    density (G t) x ≤ Ceiling.scaled d / (1+(G t).z sLow) := by
  have hf := ho.1 t
  have hy := outer_mem hf hx
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1),mul_comm]
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hx.1)
    (density_pos hf hy).le).trans (density_ceiling hn hw ho t hy)

theorem realized_bound (t : ℝ) (hne : project d (G t) w ≠ center d (G t) w) :
    let z := (G t).z sLow
    total d (G t) w ≤ 2*(Ceiling.scaled d/(1+z)) *
      √((1-z)/ratio d z) * (TrialFlow.trial d (G t) w).No := by
  have hz := (ho.1 t).level low_band
  exact total_const hn (ho.1 t) hw (occurs_regular ho hn.low hw t) hne
    (div_nonneg (Ceiling.scaled_pos hn.low).le (add_nonneg zero_le_one hz.1))
    (fun _ hx => uniform_bound hn hw ho t hx)

omit hn hw ho in
theorem positive_exterior (h : Recur.Peak d w G)
    (hne : project d (G 0) w ≠ center d (G 0) w) :
    0 < (TrialFlow.trial d (G 0) w).No := by
  by_contra! hu
  have hn := h.near
  have hf := h.occurs.1 0
  have hw := h.speed
  have hr := radius_pos hn hf hw
  have hi := mismatch_nonneg hn hf hw
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  have ht : 0 < total d (G 0) w := by
    have hg := hn.1
    have ha := scaled_pos hn
    unfold total cost increment
    positivity
  have hp := ht.trans_le (realized_bound hn hw h.occurs 0 hne)
  have hz := (hf.level low_band).1
  have hc := Ceiling.scaled_pos hn.low
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu)) hp

end JointMass

end PeriodicFronts

module
public import Solutions.HighSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure variation on subintervals at large distance
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem right_sep (hz : z ∈ levels) (hp : 0 < z)
    (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z) (hxy : y ≤ x) (hv : l ≤ y)
    (ht : 0 ≤ t) (ha : Front l t) :
    TraceCost.separation z y x ≤ distance z/4+t := by
  rcases ha with he|he
  · rw [sep_symm hz,sep_eq hz hp hx hy,abs_of_nonneg (sub_nonneg.mpr
      (Reset.distance_inc.monotoneOn (shorter hz hy) (shorter hz hx) hxy))]
    have hu := RationalResponse.complete (dist_pos hz hp) (firstCol z x - firstCol z y)
    have hl := tail_linear (shorter hz hx) (shorter hz hy)
    have hv' : 2/(1+y) ≤ 1+t := by
      rw [div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos hy.1)]
      linarith only [he,hv,mul_le_mul_of_nonneg_left hv ht]
    unfold firstCol tailLog at *
    linarith only [hu,hl,hv']
  exact (RationalResponse.separation_quarter hz hp hy hx).trans (add_le_add_right he _)

variable (h : Zone d f w)
include h

theorem Zone.difference (hy : y ∈ Icc 0 (f.z sLow)) (he : y ∈ Icc l r)
    (ht : 0 ≤ t) (ha : Front l t) (hb : Back r t) (hH : 0 ≤ H)
    (hh : distance (f.z sLow)/4+t ≤ H^2) :
    |press f w y - TrialFlow.project d f w| ≤ H*(TrialFlow.trial d f w).Ni := by
  obtain ⟨x,hx,hx'⟩ := (project_spec (d := d) h.valid h.speed).1
  have hz := h.valid.level low_band
  have hd : TraceCost.separation (f.z sLow) y x ≤ H^2 := by
    rcases le_total x y with hu|hu
    · exact (left_sep hz h.positive h.far hx hy hu he.2 ht hb).trans hh
    exact (right_sep hz h.positive hx hy hu he.1 ht ha).trans hh
  have hr := h.regular
  have hf := h.valid
  have hp := read_square (regularity hr) hz (stepTest (f.z sLow) y x)
  rw [read_step (regularity hr) hz (field_end hf _) hy hx,
    field_eq _ _ (shorter hz hy),field_eq _ _ (shorter hz hx),dev,dev,sub_sub_sub_cancel_right,
    TraceCost.interior hf hr] at hp
  apply le_of_sq_le_sq _ (mul_nonneg hH (Ni_nonneg d f w))
  rw [← hx',sq_abs,mul_pow,mul_comm]
  exact hp.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))

end HighZone

end PeriodicFronts

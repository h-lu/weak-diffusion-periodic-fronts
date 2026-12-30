module
public import Solutions.EndShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common distance window for the center and projected pressures
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure Regime (d : ℝ) (f : Shape) (w : ℝ → ℝ) : Prop where
  near : Near d
  valid : f.Valid d
  speed : Speed w
  regular : Regular f w
  small : gap d ≤ 1/2
  floor : ∀ x ∈ levels, 1/5 ≤ press f w x
  far : 100 ≤ distance (f.z sLow)

theorem peak_regime (h : Recur.Peak d w G) (hg : gap d ≤ 1/2)
    (hx : 100 ≤ distance ((G 0).z sLow)) : Regime d (G 0) w :=
  ⟨h.near,h.occurs.1 0,h.speed,occurs_regular h.occurs h.near.low h.speed 0,hg,
    fun _ => floor h.near h.speed h.occurs 0,hx⟩

theorem linear_exp (hx : 100 ≤ X) : 3456 * X ≤ exp X := by
  have h : 25 ≤ X/4 := by linarith only [hx]
  have h0 : 0 ≤ X/4 := by linarith only [hx]
  have he := pow_le_pow_left₀ h0 (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp (X/4))) 4
  rw [← Real.exp_nat_mul, Nat.cast_ofNat,show 4 * (X/4) = X by ring] at he
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 3) h0
  linarith only [he,h₁,hx]

variable (h : Regime d f w)
include h

theorem Regime.narrow : distance (f.z sLow) * capLength d ≤ 1/384 := by
  linarith only [mul_le_mul_of_nonneg_right (linear_exp h.far) (cap_mem h.near).1,
    cap_decay h.near h.valid h.speed h.small h.floor]

theorem Regime.center_bounds : distance (f.z sLow) ≤ 20 * center d f w ∧
    center d f w ≤ 12 * distance (f.z sLow) :=
  ⟨center_lower h.near h.valid h.speed h.small h.floor h.far,
    center_upper h.near h.valid h.speed h.small h.floor h.far⟩

theorem Regime.project_bounds : distance (f.z sLow) ≤ 20 * project d f w ∧
    project d f w ≤ 12 * distance (f.z sLow) := by
  have hz := h.valid.level low_band
  have hp := project_pos h.valid h.speed
  have he := content_window h.valid h.speed hp hz
  constructor
  · rcases lt_or_ge (project d f w) (center d f w) with hl|hl
    · have hm := mul_le_mul hz.2.le (reach_le h.near h.valid)
        (Sweep.reach_pos h.valid).le zero_le_one
      have ha := (order_below h.near h.valid h.speed hl).2.trans (scaled_upper h.near)
      linarith only [he.2,mul_le_mul_of_nonneg_left hm hp.le,
        mul_le_mul_of_nonneg_left ha hp.le,hp]
    linarith only [hl,h.center_bounds.1]
  rcases le_or_gt (project d f w) (center d f w) with hl|hl
  · exact hl.trans h.center_bounds.2
  have ha := (scaled_lower h.near h.small).trans (order_above h.near h.valid h.speed hl).2
  linarith only [he.1,mul_le_mul_of_nonneg_left ha hp.le,h.far]

theorem Regime.short (hne : project d f w ≠ center d f w) :
    1-f.z sLow ≤ 4 * project d f w * gap d := by
  have hc := (cap_mem h.near).1
  rcases lt_or_gt_of_ne hne with hp|hp
  · apply short_below h.near h.valid h.speed hp
    linarith only [mul_le_mul_of_nonneg_right h.project_bounds.2 hc,h.narrow]
  apply short_above h.near h.valid h.speed hp
  linarith only [mul_le_mul_of_nonneg_right h.center_bounds.2 hc,h.narrow]

end EndGap

end PeriodicFronts

module
public import Solutions.TrialRateBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Linear tail bound for the time derivative of the full remaining primitive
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

theorem actual_inner (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
    (hy : y ≤ f.z sLow) :
    actualRate f w (optWidth d f w p y) y = -priorRate f w y := by
  have hz := (hf.level low_band).2
  have he : dev f w (f.z sLow) = 0 := sub_self _
  rw [opt_inner hn hf hw hp hy,actualRate,ite_eq_right (hy.trans_lt hz).ne,
    sub_sub_cancel,max_eq_right hy,afterRate,he]
  have hL := sub_pos.mpr hz
  field_simp
  ring

variable (Γ : Frame d a b C w G)
include Γ

theorem actual_bound (t : ℝ) (hp : a ≤ p) (hy : y ∈ levels) :
    |actualRate (path G t) w (optWidth d (path G t) w p y) y| ≤
      (C+b)/floorWidth d a * (1-y) := by
  have H := Γ.graph t
  have ha := H.lower
  have hq := ha.trans_le hp
  have hL := floor_pos Γ.near ha
  have hr := width_lower Γ.near (Γ.valid t) Γ.speed ha (fun _ hx => (H.range _ hx).1) hp
    (project_level (Γ.valid t) hy.2.le)
  change floorWidth d a ≤ optWidth d (path G t) w p y at hr
  have hv := add_pos H.pos H.upper
  rcases le_total y ((path G t).z sLow) with he|he
  · rw [actual_inner Γ.near (Γ.valid t) Γ.speed hq he,abs_neg]
    rw [opt_inner Γ.near (Γ.valid t) Γ.speed hq he] at hr
    apply (prior_bound Γ t hy).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    exact mul_le_mul_of_nonneg_left (hr.trans (sub_le_sub_left he _)) hv.le
  have hm : 1-optWidth d (path G t) w p y ≤ y := by
    rw [opt_outer _ _ _ _ he]
    exact sub_le_comm.mp (W_bounds Γ.near (Γ.valid t) Γ.speed hq ⟨he,hy.2.le⟩).2.1
  rw [actualRate,ite_eq_right hy.2.ne,max_eq_left hm,sub_self,zero_add,abs_div,
    abs_of_pos (hL.trans_le hr),div_mul_eq_mul_div,mul_comm (C+b)]
  exact div_le_div₀ (mul_nonneg (sub_nonneg.mpr hy.2.le) hv.le) (after_bound Γ t hy) hL hr

theorem restRate_bound (t : ℝ) (hp : p ∈ Icc a b) (hy : y ∈ levels)
    (hH : 0 < H) (hR : ∀ x ∈ Icc (0:ℝ) 1, |response (path G t) w p x| ≤ H) :
    |restRate d (path G t) w y p| ≤
      (H + kernelBound d (path G t) w a b * H + (C+b)/floorWidth d a)*(1-y) := by
  have he := projected_tail Γ.near (Γ.valid t) Γ.speed (Γ.graph t).lower
    (fun _ hx => ((Γ.graph t).range _ hx).1) hp hy hH hR
  change |optRate d (path G t) w p 1 - (accumulated (path G t) w p
      (optWidth d (path G t) w p y) y + actualRate (path G t) w (optWidth d (path G t) w p y) y)| ≤ _
  rw [← sub_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add he (actual_bound Γ t hp.1 hy))

end TrialFlow

end PeriodicFronts

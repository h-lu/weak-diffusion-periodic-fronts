module
public import Solutions.ResetGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dissipation by the actual signed generator on every past slice
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Green
variable {g u v : ℝ → ℝ} {C : ℝ}

def form (f : Shape) (w v u : ℝ → ℝ) (x : ℝ) :=
  2*u x*(ρ f w v x*linear f w u x)

namespace Law
variable (h : Law d f w v)
include h

theorem form_int (hs : Slice u g C) : IntegrableOn (form f w v u) levels := by
  obtain ⟨M,hM,hb⟩ := h.rho_bound
  obtain ⟨D,hD,hd⟩ := h.linear_bound hs.pos
  have hc := h.rho_cont.mul (h.linear_cont hs.domain)
  refine integrable_by_square (C := 2*(11*C)*(M*D))
    ((continuousOn_const.mul hs.regular.cont).mul hc) ?_
  intro x hx
  rw [form,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,
    abs_of_pos (h.positive hx)]
  have ht := mul_le_mul (hb x hx) (hd _ _ hs x hx) (abs_nonneg _) hM.le
  have hp := size_pos hx
  have hC := hs.pos
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hs.height hx) (by norm_num : (0:ℝ) ≤ 2))
    ht (mul_nonneg (h.positive hx).le (abs_nonneg _)) (by positivity)).trans_eq (by ring)

theorem variation_int (hs : Slice u g C) : IntegrableOn (variation f w v u) levels := by
  have hi := ((h.stationary hs.square_domain).1.sub (h.form_int hs)).sub (h.diss_int hs)
  refine hi.congr_fun ?_ measurableSet_Ico
  intro x hx
  dsimp only [Pi.sub_apply,form]
  rw [h.square_identity hs.regular hx,add_sub_cancel_left]

theorem signed_bound (hs : Slice u g C) :
    -(97/100)*energy v u ≤ ∫ x in levels, variation f w v u x :=
  h.jump_lower hs (h.variation_int hs)

theorem integrated_identity (hs : Slice u g C) :
    -(∫ x in levels, form f w v u x) = energy v u + ∫ x in levels, variation f w v u x := by
  obtain ⟨hi,he⟩ := h.stationary hs.square_domain
  rw [energy,← integral_add (h.diss_int hs) (h.variation_int hs),
    ← zero_sub,← he,← integral_sub hi (h.form_int hs)]
  exact setIntegral_congr_fun measurableSet_Ico (fun _ hx => h.square_identity hs.regular hx)

theorem dissipates (hs : Slice u g C) :
    (∫ x in levels, form f w v u x) ≤ -(3/100)*energy v u := by
  linarith only [h.integrated_identity hs,h.signed_bound hs]

theorem coercive (hs : Slice u g C) (h₀ : u 0 = 0) :
    (∫ x in levels, 2*u x*(ρ f w v x*linear f w u x)) ≤
      -(3/1000)*(∫ x in levels, u x ^ 2) := by
  change (∫ x in levels, form f w v u x) ≤ -(3/1000)*(∫ x in levels, square u x)
  linarith only [h.dissipates hs,h.energy_controls hs h₀]

end Law

end Reset

end PeriodicFronts

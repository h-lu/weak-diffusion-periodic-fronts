module
public import Solutions.AdverseMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise majorants for the two adverse variations
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {g u v : ℝ → ℝ} {C : ℝ}
namespace Law
variable (h : Law d f w v)
include h

open Green Stationary

omit h in
theorem young (x y z : ℝ) :
    (x-z)^2 ≤ 763/239*(y-z)^2 + 763/524*(x-y)^2 := by
  linarith only [sq_nonneg (524*(y-z)-239*(x-y))]

theorem minus_cost (hn : Near d) (hs : Slice u g C) (hy : y ∈ levels) (ht : t ∈ Ioo (0:ℝ) 1) :
    v y*U f w y*jump f u y t ≤
      (1/(419/1000)*energy v u*share v (U f w) y)*extent t +
      (1/(525/1000)*(5/3)*energy v u*distance y) := by
  have he := h.energy_nonneg u
  rcases le_total y (Z f t) with ha|ha
  · have hi := mul_le_mul_of_nonneg_left
      (h.jump_low hn hs hy (Ioo_subset_Ioc_self ht) ha) (h.share_U hy)
    rw [← mul_assoc,share_mul h.U_mass] at hi
    linarith only [hi,mul_nonneg he (distance_nonneg hy)]
  have hi := h.jump_tail hs hy (Ioo_subset_Icc_self ht) ha
  have hp := mul_nonneg (h.pos hy).le (show 0 ≤ jump f u y t from sq_nonneg _)
  have hx : 0 ≤ extent t := by
    have ht' := ht.1
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (by positivity)) (by norm_num)
  linarith only [hi,mul_le_mul_of_nonneg_right (U_upper h.valid h.speed hy) hp,
    mul_nonneg (mul_nonneg he (h.share_U hy)) hx]

theorem plus_cost (hs : Slice u g C) (hy : y ∈ levels) (ht : t ∈ Ioo (0:ℝ) 1)
    (hl : 387/1000 ≤ t) :
    v y*V f w y*jump f u y t ≤
      763/239*(v y*V f w y*jump f u y 1) +
      (763/524*((148/100)/(466/1000)*((45/100)/(387/1000)))*energy v u*
        share v (V f w) y)*(1-t) := by
  have hm := mul_le_mul_of_nonneg_left
    (h.jump_high hs (Ioo_subset_Icc_self ht) hl) (h.share_V hy)
  rw [← mul_assoc,share_mul h.V_mass] at hm
  have hh := mul_le_mul_of_nonneg_left (young (u (Z f t)) (u (Z f 1)) (u y))
    (mul_nonneg (h.pos hy).le (V_pos h.valid h.speed hy).le)
  unfold jump
  linarith only [hm,hh]

/-- When the observations stay close, route the early difference through
the low atom. This only uses distance differences, even for large d. -/
theorem jump_short (hh : ShortSpan f) (hs : Slice u g C) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x in levels, v x*U f w x)*(u (Z f t)-u (Z f 0))^2 ≤
      ((3/10)/(419/1000))*energy v u := by
  have hi := Ioo_subset_Icc_self ht
  have hz := Z_mem h.valid hi
  have hl := h.valid.level low_band
  have he := h.segment hs hz hl (Z_bounds h.valid hi).2
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 419/1000) h.U_mass.le)
    (fun x hx => h.low ⟨hz.1.trans hx.1,hx.2.trans_lt hl.2⟩ hx.2)
  have hd := hh 0 ⟨le_rfl,zero_le_one⟩
  rw [Z_zero] at hd ⊢
  have hm := distance_inc.monotoneOn (h.valid.level high_band) hz (Z_bounds h.valid hi).1
  have hb : distance (f.z sLow) - distance (Z f t) ≤ 3/10 := by linarith only [hd,hm]
  linarith only [he,mul_le_mul_of_nonneg_left hb (h.energy_nonneg u)]

theorem early_budget (hs : Slice u g C) (hy : y ∈ levels) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (∀ t ∈ Ioo (0:ℝ) 1, v y*U f w y*jump f u y t ≤ a*extent t+b) ∧
      255/1000*a+105/1000*b ≤
        (61/100*share v (U f w) y + 1/3*distance y)*energy v u +
        W w 0 * (v y*U f w y*jump f u y 0) := by
  have he := h.energy_nonneg u
  have hd := distance_nonneg hy
  have hu := h.share_U hy
  have h₀ : 0 ≤ v y * U f w y * jump f u y 0 :=
    mul_nonneg (mul_nonneg (h.pos hy).le (U_pos h.valid h.speed hy).le) (sq_nonneg _)
  have hw₀ := mul_le_mul_of_nonneg_right (W_ends h.speed).1.1.le h₀
  rcases h.region with hn|hh
  · refine ⟨_,_,by positivity,by positivity,fun _ ht => h.minus_cost hn hs hy ht,?_⟩
    linarith only [hw₀,h₀,mul_nonneg hu he]
  refine ⟨0,2*(v y*U f w y*jump f u y 0)+2*((3/10)/(419/1000))*energy v u*share v (U f w) y,
    le_rfl,by positivity,?_,?_⟩
  · intro t ht
    have hm := mul_le_mul_of_nonneg_left (h.jump_short hh hs ht) hu
    rw [← mul_assoc,share_mul h.U_mass] at hm
    have hj : jump f u y t ≤ 2*jump f u y 0 + 2*(u (Z f t)-u (Z f 0))^2 := by
      unfold jump
      linarith only [sq_nonneg (u (Z f t) - 2*u (Z f 0) + u y)]
    linarith only [hm,mul_le_mul_of_nonneg_left hj
      (mul_nonneg (h.pos hy).le (U_pos h.valid h.speed hy).le)]
  linarith only [hw₀,h₀,mul_nonneg hu he,mul_nonneg hd he]

theorem cost (hs : Slice u g C) (hy : y ∈ levels) :
    -(61/100*share v (U f w) y + 1/3*distance y + 1/8*share v (V f w) y) * energy v u ≤
      v y * act f w y (jump f u y) := by
  have he := h.energy_nonneg u
  obtain ⟨a,b,ha,hb,hl,hp⟩ := h.early_budget hs hy
  have hv := h.share_V hy
  have h₁ : 0 ≤ v y * V f w y * jump f u y 1 :=
    mul_nonneg (mul_nonneg (h.pos hy).le (V_pos h.valid h.speed hy).le) (sq_nonneg _)
  have hi := adverse_jump h.valid h.speed hy (h.pos hy).le (h.jump_cont hs.regular y)
    (fun _ => sq_nonneg _) ha hb (by positivity) (by positivity)
    hl (fun _ ht hl => h.plus_cost hs hy ht hl)
  unfold act
  linarith only [hi,hp,mul_le_mul_of_nonneg_right (W_ends h.speed).2.1.le h₁,
    mul_nonneg he hv]

end Law

end Reset

end PeriodicFronts

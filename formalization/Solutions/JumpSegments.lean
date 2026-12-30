module
public import Solutions.SegmentEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Energy estimates for the observation differences on both sides of the crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Green Stationary
variable {g u v : ℝ → ℝ} {C : ℝ}

def jump (f : Shape) (u : ℝ → ℝ) (y t : ℝ) := (u (Z f t)-u y)^2

def extent (t : ℝ) := arsinh ((90/100)/t)/2

def share (v F : ℝ → ℝ) (y : ℝ) := v y * F y / (∫ x in levels, v x * F x)

theorem share_mul {F : ℝ → ℝ} (hh : 0 < ∫ x in levels, v x*F x) (y : ℝ) :
    share v F y * (∫ x in levels, v x*F x) = v y * F y := div_mul_cancel₀ _ hh.ne'

theorem share_total {F : ℝ → ℝ} (hh : 0 < ∫ x in levels, v x*F x) :
    (∫ y in levels, share v F y) = 1 := by
  unfold share
  rw [integral_div,div_self hh.ne']

namespace Law
variable (h : Law d f w v)
include h

theorem share_U (hy : y ∈ levels) : 0 ≤ share v (U f w) y :=
  (div_pos (mul_pos (h.pos hy) (U_pos h.valid h.speed hy)) h.U_mass).le

theorem share_V (hy : y ∈ levels) : 0 ≤ share v (V f w) y :=
  (div_pos (mul_pos (h.pos hy) (V_pos h.valid h.speed hy)) h.V_mass).le

theorem jump_cont (hu : Smooth u) (y : ℝ) : ContinuousOn (jump f u y) (Icc 0 1) :=
  ((hu.cont.comp (Z_cont h.valid) (fun _ ht => Z_mem h.valid ht)).sub continuousOn_const).pow 2

theorem jump_low (hn : Near d) (hs : Slice u g C) (hy : y ∈ levels) (ht : t ∈ Ioc (0:ℝ) 1)
    (hyt : y ≤ Z f t) :
    (∫ x in levels, v x*U f w x)*jump f u y t ≤
      (1/(419/1000))*energy v u*extent t := by
  have hi := Ioc_subset_Icc_self ht
  have hz := Z_mem h.valid hi
  have hl := (Z_bounds h.valid hi).2
  have he := h.segment hs hy hz hyt (mul_nonneg (by norm_num : (0:ℝ) ≤ 419/1000) h.U_mass.le)
    (fun x hx => h.low ⟨hy.1.trans hx.1,hx.2.trans_lt hz.2⟩ (hx.2.trans hl))
  have hh : distance (Z f t)-distance y ≤ extent t :=
    (sub_le_self _ (distance_nonneg hy)).trans (Z_distance h.valid hn ht)
  unfold jump
  linarith only [he,mul_le_mul_of_nonneg_left hh (h.energy_nonneg u)]

theorem jump_tail (hs : Slice u g C) (hy : y ∈ levels) (ht : t ∈ Icc (0:ℝ) 1)
    (hyt : Z f t ≤ y) : v y * jump f u y t ≤ 5/3*energy v u*distance y := by
  have hz := Z_mem h.valid ht
  have he := h.segment hs hz hy hyt (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/5) (h.pos hy).le)
    (fun x hx => by
      have hx' : x ∈ levels := ⟨hz.1.trans hx.1,hx.2.trans_lt hy.2⟩
      linarith only [h.drop hx' hy hx.2])
  rw [jump,sub_sq_comm]
  linarith only [he,mul_nonneg (h.energy_nonneg u) (distance_nonneg hz)]

theorem jump_high (hs : Slice u g C) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    (∫ x in levels, v x*V f w x)*(u (Z f t)-u (Z f 1))^2 ≤
      (148/100)/(466/1000) * ((45/100)/(387/1000)) * energy v u * (1-t) := by
  have hz := Z_mem h.valid ht
  have hh := h.valid.level high_band
  have he := h.segment hs hh hz (Z_bounds h.valid ht).1
    (mul_nonneg (by norm_num : (0:ℝ) ≤ (466/1000)/(148/100)) h.V_mass.le)
    (fun x hx => h.high ht hl ⟨hh.1.trans hx.1,hx.2.trans_lt hz.2⟩ hx.2)
  rw [Z_one]
  linarith only [he,mul_le_mul_of_nonneg_left (Region.last_distance h.valid h.region ht hl)
    (h.energy_nonneg u)]

end Law

end Reset

end PeriodicFronts

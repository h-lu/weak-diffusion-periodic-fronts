module
public import Solutions.SpeedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Monotone interior derivative of the speed, including the early sign
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary
variable {w m p : ℝ → ℝ} {s t : ℝ}

def dropR (x : ℝ) := 30*(x+3/50)^2-3
def weightDen (x : ℝ) := x^2*dropR x
def reciprocalRate (x : ℝ) := 1/(7*weightDen x)

theorem drop_pos (hx : x < eL ∨ eR < x) : 0 < dropR x := by
  have hd := R_slope hx
  rw [(R_deriv x).deriv] at hd
  unfold dropR
  linarith only [hd]

theorem den_pos (hx : x < eL ∨ eR < x) : 0 < weightDen x := by
  have hn : x ≠ 0 := by
    rcases hx with h|h <;> linarith [outer_signs.1,outer_signs.2]
  exact mul_pos (sq_pos_of_ne_zero hn) (drop_pos hx)

theorem den_left (ha : y < eL) (hxy : x ≤ y) : weightDen y ≤ weightDen x := by
  have hy : y+3/50 ≤ 0 := by
    unfold eL at ha
    linarith [inv_root.1]
  have hv : (y+3/50)^2 ≤ (x+3/50)^2 :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ -(y+x+2*(3/50)) by linarith)]
  have hyx : y^2 ≤ x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ -(y+x) by linarith)]
  exact mul_le_mul hyx (by unfold dropR; linarith only [hv])
    (drop_pos (.inl ha)).le (sq_nonneg x)

theorem den_right (ha : eR < x) (hxy : x ≤ y) : weightDen x ≤ weightDen y := by
  have hx := outer_signs.2.trans ha
  have hv : (x+3/50)^2 ≤ (y+3/50)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact mul_le_mul (pow_le_pow_left₀ hx.le hxy 2)
    (by unfold dropR; linarith only [hv]) (drop_pos (.inr ha)).le (sq_nonneg y)

theorem outer_strict (h : Outer m p) (hs : s ∈ Ioo sLow sHigh) :
    m s < eL ∧ eR < p s := by
  have hb : s ∈ band := Ioo_subset_Icc_self hs
  exact ⟨(h.monotone.1 low_band hb hs.1).trans_le (h.2.2 _ low_band).2.1,
    (h.2.2 _ high_band).2.2.2.trans_lt (h.monotone.2 hb high_band hs.2)⟩

theorem rate_deriv {a : ℝ → ℝ} (ha : ContinuousOn a band)
    (he : ∀ s ∈ band, R (a s) = s) (hs : s ∈ Ioo sLow sHigh)
    (hx : a s < eL ∨ eR < a s) :
    HasDerivAt (fun v => 1/F (a v)) (reciprocalRate (a s)) s := by
  have hb : band ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hd : HasDerivAt R (-dropR (a s)) (a s) :=
    (R_deriv _).congr_deriv (by unfold dropR; ring)
  have hp := drop_pos hx
  have hc := HasDerivAt.of_local_left_inverse (ha.continuousAt hb) hd
    (neg_ne_zero.mpr hp.ne') (Eventually.mono hb he)
  have hn : a s ≠ 0 := by
    rcases hx with h|h <;> linarith [outer_signs.1,outer_signs.2]
  have hf : F (a s) ≠ 0 := mul_ne_zero (by norm_num) hn
  apply ((hasDerivAt_const s (1:ℝ)).div (hc.const_mul 7) hf).congr_deriv
  unfold reciprocalRate weightDen
  field_simp
  ring

theorem speed_deriv (h : Outer m p) (hs : s ∈ Ioo sLow sHigh) :
    HasDerivAt (speedSum m p) (reciprocalRate (p s) - reciprocalRate (m s)) s := by
  obtain ⟨hl,hr⟩ := outer_strict h hs
  have hm := rate_deriv h.1 (fun s hs => (h.2.2 _ hs).1) hs (.inl hl)
  have hp := rate_deriv h.2.1 (fun s hs => (h.2.2 _ hs).2.2.1) hs (.inr hr)
  apply (hp.fun_sub hm).congr_of_eventuallyEq
  filter_upwards [show band ∈ 𝓝 s from Icc_mem_nhds hs.1 hs.2] with t ht
  rw [speedSum,abs_of_neg (h.signs ht).1,div_neg,sub_eq_add_neg,add_comm]

theorem speed_increasing_deriv (hw : Speed w) : MonotoneOn (deriv w) (Ioo sLow sHigh) := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  intro s hs t ht hst
  obtain ⟨hl,_⟩ := outer_strict h hs
  obtain ⟨_,hr⟩ := outer_strict h ht
  have h₁ := h.monotone.1.antitoneOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst
  have h₂ := h.monotone.2.antitoneOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst
  rw [(speed_deriv h hs).deriv,(speed_deriv h ht).deriv]
  apply sub_le_sub
  · apply one_div_le_one_div_of_le (mul_pos (by norm_num) (den_pos (.inr hr)))
    exact mul_le_mul_of_nonneg_left (den_right hr h₂) (by norm_num)
  apply one_div_le_one_div_of_le (mul_pos (by norm_num) (den_pos (.inl hl)))
  exact mul_le_mul_of_nonneg_left (den_left hl h₁) (by norm_num)

theorem speed_early (hw : Speed w) : deriv w early < 0 := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨hl,hr⟩ := outer_strict h early_mem
  have hb : early ∈ band := Ioo_subset_Icc_self early_mem
  have hm : -(29/50) ≤ m early := by
    apply (R_left.le_iff_ge (show m early ∈ Iic eL from hl.le)
      (show -(29/50:ℝ) ∈ Iic eL from by
        change _ ≤ eL
        unfold eL
        linarith [inv_root.2])).mp
    rw [(h.2.2 _ hb).1]
    exact band_sizes.2.2.le.trans (by norm_num [R])
  have hp : 51/100 ≤ p early := by
    apply (R_right.le_iff_ge (show p early ∈ Ici eR from hr.le)
      (show (51/100:ℝ) ∈ Ici eR from by
        change eR ≤ _
        unfold eR
        linarith [inv_root.2])).mp
    rw [(h.2.2 _ hb).2.2.1]
    exact band_sizes.2.2.le.trans (by norm_num [R])
  have hd := (den_left hl hm).trans_lt
    (lt_of_lt_of_le (show weightDen (-(29/50)) < weightDen (51/100) from by
      norm_num [weightDen,dropR]) (den_right (by unfold eR; linarith [inv_root.2]) hp))
  rw [(speed_deriv h early_mem).deriv,sub_neg]
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) (den_pos (.inl hl)))
    (mul_lt_mul_of_pos_left hd (by norm_num))

end Stationary
end PeriodicFronts

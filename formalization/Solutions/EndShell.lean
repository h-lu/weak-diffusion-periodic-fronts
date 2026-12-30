module
public import Solutions.EndProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass density on the short exterior intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem short_strip (hx : x ∈ Icc (0:ℝ) 1) : x ∈ strip :=
  ⟨hx.1,by linarith only [hx.2]⟩

theorem short_level (hx : x ∈ Ioc (0:ℝ) 1) : 1-x ∈ levels :=
  ⟨sub_nonneg.mpr hx.2,sub_lt_self _ hx.1⟩

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem shell_upper (hp : 0 < p) (hx : x ∈ Icc (0:ℝ) 1) :
    p * shell f w p x ≤ 2 := by
  rcases hx.1.eq_or_lt with he|hh
  · rw [← he,shell_zero hf hw hp,mul_one_div_cancel hp.ne']
    norm_num
  have he := weight_bound hf hw hp (short_level ⟨hh,hx.2⟩)
  rw [sub_sub_cancel] at he
  rw [shell_eq _ _ _ ⟨hh,(short_strip hx).2⟩]
  linarith only [mul_le_mul_of_nonneg_left he hp.le,mul_one_div_cancel hp.ne']

include hn

theorem shell_floor (hp : 0 < p) (hx : x ∈ Icc (0:ℝ) 1) (ht : p*x*8 ≤ t) :
    1 ≤ multiplier t * p * shell f w p x := by
  rcases hx.1.eq_or_lt with he|hh
  · rw [← he,shell_zero hf hw hp,mul_assoc,mul_one_div_cancel hp.ne',mul_one]
    exact multiplier_one ((mul_nonneg (mul_nonneg hp.le hx.1) (by norm_num)).trans ht)
  have hv := short_level (show x ∈ Ioc (0:ℝ) 1 from ⟨hh,hx.2⟩)
  have hb := Green.B_upper hv
  rw [sub_sub_cancel] at hb
  have hz : p * B (1-x) * 4 ≤ t :=
    by linarith only [ht,mul_le_mul_of_nonneg_left hb hp.le]
  rw [shell_eq _ _ _ ⟨hh,(short_strip hx).2⟩,mul_assoc]
  refine (scaled_floor hn hf hw hp hv hz).trans (mul_le_mul_of_nonneg_left ?_
    (multiplier_pos t).le)
  have hu := velocity_pos hf hw (levels_open hv) hp
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp.le) hu.le]

theorem shell_standard (hp : 0 < p) (hx : x ∈ Icc 0 (capLength d))
    (hk : p*capLength d ≤ 8) :
    1 ≤ multiplier 64 * p * shell f w p x := by
  have hm := (mul_le_mul_of_nonneg_left hx.2 hp.le).trans hk
  exact shell_floor hn hf hw hp ⟨hx.1,hx.2.trans (cap_spec hn).1.2.le⟩
    (by linarith only [hm])

end EndGap

end PeriodicFronts

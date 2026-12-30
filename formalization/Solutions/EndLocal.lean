module
public import Solutions.EndNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A local estimate for short widths at the observed pressure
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem local_floor (hp : 0 < p) (hx : x ∈ Icc 0 (capLength d))
    (hk : p*capLength d ≤ 1/16) :
    1/2 ≤ p * shell f w p x := by
  rcases hx.1.eq_or_lt with he|hh
  · rw [← he,shell_zero hf hw hp,mul_one_div_cancel hp.ne']
    norm_num
  have hy : x ∈ Ioc (0:ℝ) 1 := ⟨hh,hx.2.trans (cap_mem hn).2⟩
  have ho := levels_open (short_level hy)
  have hs := (le_max_left _ _).trans (Sweep.product_bounds hf hw ho hp).1
  have hb := Green.B_upper (short_level hy)
  rw [sub_sub_cancel] at hb
  have hd := mul_le_mul (mul_le_mul_of_nonneg_left hb hp.le) (reach_le hn hf)
    (Sweep.reach_pos hf).le (by have := hh; positivity)
  have hv := velocity_pos hf hw ho hp
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp.le) hv.le
  rw [shell_eq _ _ _ ⟨hh,by linarith only [hy.2]⟩]
  linarith only [hs,hd,hu,(mul_le_mul_of_nonneg_left hx.2 hp.le).trans hk]

theorem local_length (hp : 0 < p) (hx : x ∈ Icc 0 (capLength d))
    (hk : p*capLength d ≤ 1/16) :
    x ≤ 2 * p * mass f w p x := by
  have hu := short_strip (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans (cap_mem hn).2⟩)
  have hi := ((shell_cont hf hw hp).mono (within_strip hu)).intervalIntegrable_of_Icc
    (μ := volume) hx.1
  have he := intervalIntegral.integral_mono_on hx.1 (intervalIntegrable_const (c := (1/2:ℝ)))
    (hi.const_mul p) (fun y hy => local_floor hn hf hw hp ⟨hy.1,hy.2.trans hx.2⟩ hk)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_const_mul] at he
  rw [mass]
  linarith only [he]

theorem local_width (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1)
    (hk : p*capLength d ≤ 1/16) :
    (TrialFlow.trial d f w).W y p ≤ 4*(1-y) + 2*p*gap d := by
  have h := W_bounds hn hf hw hp hy
  have he := local_length hn hf hw hp ⟨h.1.le,h.2.2⟩ hk
  have hv := ext_level hf hy
  have ha := scaled_mass_upper hf hw hp
    (show 1-y ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hy.2,sub_le_self _ hv.1⟩)
  obtain ⟨a,_,ha',_,hh⟩ := bracket hf hw
  have ht := (tail_bound hf hw ha' (fun _ hx => (hh _ hx).1) hv).1
  rw [priced hn hf hw hp hy] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
    (by linarith only [ha,mul_nonneg hp.le ht]))

end EndGap

end PeriodicFronts

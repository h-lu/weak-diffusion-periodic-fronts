module
public import Solutions.ShellMinorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An increment lower bound with the exponential evaluated at the midpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem tangent_exp (x y : ℝ) : exp y * (x-y+1) ≤ exp x := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,add_sub_cancel] at he
  exact he

theorem Minorant.original (h : Minorant f w p ρ m c) (hρ : 0 < ρ)
    (hx : x ∈ Icc 0 ρ) :
    m * exp (c*(1-x/ρ)) ≤ p * shell f w p x := by
  have he := h (x/ρ) ⟨div_nonneg hx.1 hρ.le,(div_le_one hρ).mpr hx.2⟩
  rwa [mul_div_cancel₀ _ hρ.ne'] at he

theorem midpoint (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
    (hρ : ρ ∈ Ioc (0:ℝ) 1) (hm : 0 ≤ m) (h : Minorant f w p ρ m c)
    (ha : 0 ≤ a) (hb : b ≤ ρ) (hab : a ≤ b) :
    m * (b-a) * exp (c*(1-(a+b)/(2*ρ))) ≤ p * (mass f w p b - mass f w p a) := by
  let v := c*(1-(a+b)/(2*ρ))
  let H := fun x : ℝ => (c-v+1) - (c/ρ)*x
  have hs := hρ.1
  have he (x : ℝ) (hx : x ∈ Icc a b) :
      (m*exp v)*H x ≤ p * shell f w p x := by
    have ht := mul_le_mul_of_nonneg_left (tangent_exp (c*(1-x/ρ)) v) hm
    refine le_trans ?_ (ht.trans (h.original hs ⟨ha.trans hx.1,hx.2.trans hb⟩))
    unfold H
    exact le_of_eq (by ring)
  have hu := EndGap.short_strip (show a ∈ Icc (0:ℝ) 1 from ⟨ha,hab.trans (hb.trans hρ.2)⟩)
  have hv := EndGap.short_strip (show b ∈ Icc (0:ℝ) 1 from ⟨ha.trans hab,hb.trans hρ.2⟩)
  have hi := intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := c-v+1)
  have hj := (continuous_id'.intervalIntegrable a b (μ := volume)).const_mul (c/ρ)
  have hh := intervalIntegral.integral_mono_on hab ((hi.sub hj).const_mul (m*exp v))
    (((shell_cont hf hw hp).mono (strip_bridge hu hv)).intervalIntegrable.const_mul p) he
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  rw [mass_diff hf hw hp hu hv]
  refine le_trans ?_ hh
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  dsimp only [v]
  exact le_of_eq (by ring)

end ShellBound

end PeriodicFronts

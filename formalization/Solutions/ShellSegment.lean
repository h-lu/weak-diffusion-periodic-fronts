module
public import Solutions.ShellIntegrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational upper bound on any scaled mass increment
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

theorem scaled (hρ : ρ ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ρ*x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hρ.1 hx.1,(mul_le_of_le_one_right hρ.1 hx.2).trans hρ.2⟩

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem segment (hp : 0 < p) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (hu : 0 < u+v*a) (hv : 0 < u+v*b)
    (he : ∀ t ∈ Icc a b, p * shell f w p (ρ*t) * (u+v*t)^2 ≤ 1) :
    p * (mass f w p (ρ*b) - mass f w p (ρ*a)) ≤
      ρ * ((b-a) / ((u+v*a)*(u+v*b))) := by
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ρ*t ∈ strip :=
    EndGap.short_strip (scaled hρ ⟨ha.trans ht.1,ht.2.trans hb⟩)
  have h : ContinuousOn (fun t => shell f w p (ρ*t)) (Icc a b) :=
    (shell_cont hf hw hp).comp (continuousOn_const.mul (continuousOn_id' _)) hs
  have hi := (h.intervalIntegrable_of_Icc (μ := volume) hab).const_mul p
  have hg := mul_le_mul_of_nonneg_left (integral_upper hab hu hv hi he) hρ.1
  rw [intervalIntegral.integral_const_mul,mul_left_comm,
    show (ρ * ∫ x in a..b, shell f w p (ρ*x)) = ∫ x in ρ*a..ρ*b, shell f w p x from
      intervalIntegral.smul_integral_comp_mul_left (shell f w p) ρ] at hg
  rw [mass_diff hf hw hp (hs _ (left_mem_Icc.mpr hab)) (hs _ (right_mem_Icc.mpr hab))]
  exact hg

end ShellBound

end PeriodicFronts

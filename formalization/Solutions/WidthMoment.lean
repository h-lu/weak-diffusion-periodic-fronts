module
public import Solutions.WidthCentered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integration of a bound with a centered first moment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem integral_linear {P F : ℝ → ℝ} (hz : z ∈ levels)
    (hi : IntegrableOn P (Ico z 1)) (hj : IntegrableOn F (Ico z 1))
    (he : ∀ y ∈ Ico z 1, k * P y ≤
      a*F y+b+c*(1-y)+v*((1-y)-(1-z)/2)) :
    k * (∫ y in Ico z 1, P y) ≤ a*(∫ y in Ico z 1, F y) + b*(1-z)+c*((1-z)^2/2) := by
  have hm (u : ℝ) := integrableOn_const (μ := volume) (s := Ico z 1)
    (C := u) measure_Ico_lt_top.ne
  obtain ⟨ht,hv⟩ := Ceiling.tail_weight hz
  have hh (u : ℝ) : (∫ _ in Ico z 1, u) = (1-z)*u := by
    rw [setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hz.2.le),smul_eq_mul]
  have h₁ : IntegrableOn (fun x => a * F x+b) (Ico z 1) := (hj.const_mul a).add (hm b)
  have h₂ : IntegrableOn (fun x => a * F x+b+c*(1-x)) (Ico z 1) := h₁.add (ht.const_mul c)
  have h₃ : IntegrableOn (fun x => (1-x)-(1-z)/2) (Ico z 1) := ht.sub (hm ((1-z)/2))
  have hu := setIntegral_mono_on (hi.const_mul k) (h₂.add (h₃.const_mul v))
    measurableSet_Ico he
  simp only [Pi.add_apply,Pi.sub_apply] at hu
  rw [integral_const_mul,integral_add h₂ (h₃.const_mul _),integral_add h₁ (ht.const_mul _),
    integral_add (hj.const_mul _) (hm _),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub ht (hm _),hv,hh,hh] at hu
  linarith only [hu]

theorem reflect_cost (F : ℝ → ℝ) (hz : z ≤ 1) :
    (∫ y in Ico z 1, F (1-y)) = ∫ y in (0:ℝ)..1-z, F y := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz,
    intervalIntegral.integral_comp_sub_left,sub_self]

end WidthBound

end PeriodicFronts

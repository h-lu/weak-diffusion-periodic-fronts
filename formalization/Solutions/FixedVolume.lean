module
public import Solutions.FixedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact harmonic volume and a chord bound for exterior mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace FixedTail
open TrialFlow EndGap CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def volumeFactor (y : ℝ) := 2 * (log 2 - log (1+y))

theorem volume_bound (hy : y ∈ levels) :
    volumeFactor y ≤ (1-y) + 1/(1+y) * ((1-y)^2/2) := by
  obtain ⟨hi,he⟩ := Radial.log_integral hy
  obtain ⟨hj,hf⟩ := Ceiling.tail_weight hy
  have ha := integrableOn_const (μ := volume) (s := Ico y 1)
    (C := (1:ℝ)) measure_Ico_lt_top.ne
  have hb := hj.const_mul (1/(1+y))
  have hh := setIntegral_mono_on (hi.const_mul 2) (ha.add hb) measurableSet_Ico
  have hd : ∀ x ∈ Ico y 1, 2*(1/(1+x)) ≤ 1 + (1/(1+y))*(1-x) := by
    intro x hx
    have h₁ : 0 < 1+y := by linarith only [hy.1]
    have h₂ : 0 < 1+x := by linarith only [h₁,hx.1]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2.le)]
  specialize hh hd
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,he,integral_add ha hb,integral_const_mul,hf,
    setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hy.2.le),smul_eq_mul,
    mul_one] at hh
  exact hh

theorem mass_upper {U : ℝ → ℝ} (hy : y ∈ levels)
    (hi : IntegrableOn (fun x => (1-x)*U x) levels)
    (hu : ∀ x ∈ levels, B x * (U x + m) ≤ C) :
    2 * (∫ x in Ico y 1, (1-x)*U x) + m*(1-y)^2 ≤ C * volumeFactor y := by
  have hs : Ico y 1 ⊆ levels := Ico_subset_Ico_left hy.1
  obtain ⟨ha,he⟩ := Radial.log_integral hy
  obtain ⟨hb,hh⟩ := Ceiling.tail_weight hy
  have ht := setIntegral_mono_on (hi.mono_set hs)
    ((ha.const_mul C).sub (hb.mul_const m)) measurableSet_Ico
  have hd : ∀ x ∈ Ico y 1, (1-x)*U x ≤ C*(1/(1+x))-(1-x)*m := by
    intro x hx
    have he := hu x (hs hx)
    rw [Green.B_split] at he
    rw [← mul_div_assoc,mul_one,le_sub_iff_add_le,le_div_iff₀
      (add_pos_of_pos_of_nonneg one_pos (hs hx).1)]
    linarith only [he]
  specialize ht hd
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (ha.const_mul _) (hb.mul_const _),
    integral_const_mul,integral_mul_const,he,hh] at ht
  unfold volumeFactor
  linarith only [ht]

end FixedTail

end PeriodicFronts

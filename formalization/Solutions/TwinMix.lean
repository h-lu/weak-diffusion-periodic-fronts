module
public import Solutions.TwinReset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A fixed past interval controls the whole matched amplitude
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

theorem past_span {γ : ℝ} (hc : 0 < C) (hγ : 0 < γ) :
    ∃ T : ℝ, 0 < T ∧ C*exp (-γ*T) ≤ 1/2 := by
  refine ⟨2*C/γ,by positivity,?_⟩
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_div_cancel₀ _ hγ.ne']
  linarith only [Real.add_one_le_exp (2*C)]

theorem discounted {γ T : ℝ} (ht : 0 < T) (hγ : 0 < γ) (r : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hu : ∀ t, f t ≤ M) :
    (∫ t in Icc (r-T) r, exp (-γ*(r-t))*f t) ≤ M*T := by
  have h (t : ℝ) (hi : t ∈ Icc (r-T) r) : ‖exp (-γ*(r-t))*f t‖ ≤ M := by
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hf t))]
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
      (sub_nonneg.mpr hi.2))
    exact (mul_le_of_le_one_left (hf t) he).trans (hu t)
  have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) h
  rw [Real.norm_eq_abs,volume_real_Icc_of_le (sub_le_self _ ht.le),sub_sub_cancel] at hi
  exact (le_abs_self _).trans hi

def MixBound (d : ℝ) (W V : Window) (k K L A : ℝ) :=
  ∀ ε η, ∀ H : Coupling d, H.Good W V k K ε η → H.Tame K L →
    ∀ M, H.Bounded M → H.amp ≤ A*M

theorem mix_bound (d : ℝ) (W V : Window) (k : ℝ) (hK : 0 < K) (hl : 0 < L)
    (he : elliptic K ≤ L) : ∃ A, 0 < A ∧ MixBound d W V k K L A := by
  obtain ⟨C,γ,hc,hγ,hm⟩ := mixing_goal light light_mem _ _ (elliptic_pos hK) he
  obtain ⟨T,ht,hh⟩ := past_span hc hγ
  refine ⟨2*C*(285*L)*T,by positivity,?_⟩
  intro ε η H h₀ hu M hb
  have hsup : H.amp ≤ (1/2)*H.amp+C*(285*L*M*T) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    let r := t*ε
    have h₁ := hm (r-T) r (sub_lt_self _ ht) _ _ _ (h₀.reset hu hl _ _)
    have h₂ := discounted (f := fun s => levelSize light (slow ε H.source s)) ht hγ r
      (fun _ => Mix.size_nonneg (h₀.source_slice hu hl _).1.finite)
      (fun _ => h₀.source_size hu hl hb _)
    have hr : slow ε H.diff r = H.diff t := by rw [slow,show r/ε = t from
      mul_div_cancel_right₀ t h₀.visc.ne']
    rw [hr,sub_sub_cancel] at h₁
    apply h₁.trans
    exact add_le_add (mul_le_mul hh (h₀.size_le _)
      (Mix.size_nonneg (h₀.slice _).1.finite) (by norm_num)) (mul_le_mul_of_nonneg_left h₂ hc.le)
  linarith only [hsup]

end Coupling

end Twin

end PeriodicFronts

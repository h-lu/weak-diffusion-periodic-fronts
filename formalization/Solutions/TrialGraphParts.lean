module
public import Solutions.TrialGraphIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integration by parts along a pressure graph without a limiting pressure at level one
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def payoff (d : ℝ) (f : Shape) (w : ℝ → ℝ) (c : ℝ) (P : ℝ → ℝ) :=
  ∫ y in levels, row d f w c P y

def edgeValue (d : ℝ) (f : Shape) (w : ℝ → ℝ) (c p : ℝ) :=
  ∫ q in c..p, optValue d f w q 1

variable {P : ℝ → ℝ} (Γ : Frame d a b C w G) (hP : PressureGraph a b C P)
include Γ hP

theorem rest_left (hc : c ∈ Icc a b) (t : ℝ) :
    Tendsto (restIntegral d (path G t) w c P) (𝓝[>] 0) (𝓝 (edgeValue d (path G t) w c (P 0))) := by
  have hc' := hP.lower.trans_le hc.1
  have hh := moving_integral_cont hc' (remainder_cont Γ.near (Γ.valid t) Γ.speed) hP.cont
    (fun _ hy => hP.positive hy)
  have he : restIntegral d (path G t) w c P 0 = edgeValue d (path G t) w c (P 0) := by
    refine intervalIntegral.integral_congr (fun p hp => ?_)
    rw [remainder,opt_zero Γ.near (Γ.valid t) Γ.speed
      (pos_interval hc' (hP.positive zero_level) hp),sub_zero]
  rw [← he]
  exact (hh 0 zero_level).tendsto.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ico_self))

theorem rest_right (hc : c ∈ Icc a b) (t : ℝ) :
    Tendsto (restIntegral d (path G t) w c P) (𝓝[<] 1) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh : Tendsto (fun x : ℝ => bound d a * (1-x) * b) (𝓝[<] 1) (𝓝 0) := by
    simpa only [Pi.mul_apply,Pi.sub_apply,sub_self,mul_zero,zero_mul] using! ((continuous_const (y := bound d a) |>.mul ((continuous_const (y := (1:ℝ))).sub continuous_id'))
      |>.mul (continuous_const (y := b)) |>.tendsto (1:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x hx
  exact (Real.norm_eq_abs _).trans_le (rest_bound Γ hP hc t hx)

theorem graph_parts (hc : c ∈ Icc a b) (t : ℝ) :
    payoff d (path G t) w c P = edgeValue d (path G t) w c (P 0) +
      ∫ y in levels, restTerm d (path G t) w P y := by
  have h₁ := restTerm_int Γ hP t
  have h₂ := row_int Γ hP hc t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (f' := fun y => restTerm d (path G t) w P y - row d (path G t) w c P y)
    (fun _ hy => rest_deriv Γ.near (Γ.valid t) Γ.speed (hP.lower.trans_le hc.1) hP.cont
      (fun _ hx => hP.positive hx) hy (hP.rate _ (Ioo_subset_Ico_self hy)))
    ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mpr (h₁.sub h₂))
    (rest_left Γ hP hc t) (rest_right Γ hP hc t)
  unfold levels at h₁ h₂
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,
    integral_sub h₁ h₂] at he
  unfold payoff levels
  linarith only [he]

end TrialFlow

end PeriodicFronts

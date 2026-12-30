module
public import Solutions.EndVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Action and normalized response for a concentrated profile
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem small_action {F : ℝ → ℝ} (hv : 0 < v) (hF : ContinuousOn F band)
    (h₀ : F sLow = 0) (h : ∀ s ∈ band, |F s| ≤ C) (hu : 0 < u) (hq : u ≤ 1/2)
    (hh : v / Sweep.reach f ≤ u^3) (hs : share f w v ≤ 2*u) :
    |action f w v F / weight f w v| ≤ 6*u*C := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hC := (abs_nonneg _).trans (h sLow low_band)
  have hl : |localGap w F| ≤ weight f w v * C := by
    have he := localGap_const (C := 2*C) hw hF (fun s ht =>
      (abs_sub _ _).trans ((add_le_add (h _ high_band) (h _ ht)).trans_eq (two_mul C).symm))
    linarith only [he,mul_le_mul_of_nonneg_right (weight_lower hf hw hv).le hC,hC]
  have hg : |share f w v * localGap w F| ≤ 2*u*(weight f w v*C) := by
    rw [abs_mul,abs_of_nonneg (share_bounds hf hw hv).1]
    exact mul_le_mul hs hl (abs_nonneg _) (by positivity)
  rw [abs_div,abs_of_pos (weight_pos hf hw hv),div_le_iff₀ (weight_pos hf hw hv),
    action_decompose hf hv hc hF,h₀,mul_zero,mul_zero,zero_add]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_sub _ _) hg)
  linarith only [front_abs hf hv hc hF h,back_abs hf hv hw hF h,
    mul_le_mul_of_nonneg_left (small_variation hf hv hc hu hq hh hs) hC]

theorem small_response (hr : Regular f w) (hp : 0 < p) (hy : y ∈ levels)
    (hu : 0 < u) (hq : u ≤ 1/2)
    (hh : velocity f w y p / Sweep.reach f ≤ u^3)
    (hs : share f w (velocity f w y p) ≤ 2*u) :
    |(TrialFlow.trial d f w).response p y| ≤
      6*u*(√(Stationary.distance (f.z sLow))*(TrialFlow.trial d f w).Ni) := by
  have he : TraceCost.span f ≤ Stationary.distance (f.z sLow) :=
    sub_le_self _ (Reset.distance_nonneg (hf.level high_band))
  rw [response_action hf hw hp hy]
  exact small_action hf hw (velocity_pos hf hw (levels_open hy) hp)
    (signal_cont hf hw) (by simp [TrialFlow.signal])
    (fun _ ht => (TraceCost.signal_abs hf hr ht).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt he) (TraceCost.Ni_nonneg d f w))) hu hq hh hs

end EndGap

end PeriodicFronts

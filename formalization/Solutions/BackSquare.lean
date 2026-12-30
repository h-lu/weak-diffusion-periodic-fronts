module
public import Solutions.BackBarrierSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A velocity bound retaining the small and large pressure regimes together
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace BackDecay
open TrialFlow Sweep Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem scaled_square (hk : 0 < k) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (he : u ≤ k * arctan (a/k)) :
    u^2 * (1+2/5*(a/k)^2) ≤ a^2 := by
  have hi := mul_le_mul_of_nonneg_left (arctan_square (div_nonneg ha hk.le)) (sq_nonneg k)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu he 2) (by positivity)).trans
  rw [mul_pow,mul_assoc]
  exact hi.trans_eq (by field_simp)

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem early_limit :
    early w (Sweep.profile f v) ≤ scale f v * arctan ((105/1000)/scale f v) := by
  obtain ⟨c,hc⟩ := exists_cut hw
  have hh := (mass_bounds hw).1
  rw [hc.mass_minus] at hh
  exact (early_arctan hf hv hc).trans (mul_le_mul_of_nonneg_left
    (arctan_mono (div_le_div_of_nonneg_right hh (scale_pos hf hv).le)) (scale_pos hf hv).le)

theorem early_square :
    early w (Sweep.profile f v)^2 * (1+4/125*(Sweep.reach f/v)) ≤ (105/1000)^2 := by
  have hi := scaled_square (scale_pos hf hv) (by norm_num : (0:ℝ) ≤ 105/1000)
    (early_pos (fun _ hs => (profile_unit hf hv hs).1) w) (early_limit hf hw hv)
  apply le_trans _ hi
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_pow,scale_sq hf hv]
  have hr := reach_pos hf
  field_simp
  linarith only [hr]

theorem early_decay :
    (early w (Sweep.profile f v) / weight f w v)^2 * (1+4/125*(Sweep.reach f/v)) ≤ (1/5)^2 := by
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (weight_pos hf hw hv) 2)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 525/1000) (weight_lower hf hw hv).le 2
  linarith only [early_square hf hw hv,he]

end BackDecay

end PeriodicFronts

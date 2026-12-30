module
public import Solutions.PastRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cancellation of the scalar correction in the derivative of the variance
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {g u v : ℝ → ℝ} {C : ℝ}
namespace Law
variable (h : Law d f w v)
include h

open Green
variable {H G : ℝ → ℝ → ℝ}

theorem rate_average (hs : Slice u g C) :
    average (ρ f w v) (rate f w u) = -linear f w u 0 * mass (ρ f w v) := by
  obtain ⟨hi,he⟩ := h.stationary hs.domain
  unfold average rate mass
  simp only [mul_sub]
  rw [integral_sub hi (h.rho_int.mul_const _),he,integral_mul_const]
  ring

theorem quadratic_average (hs : Slice u g C) :
    average (ρ f w v) (quadraticRate f w u) =
      (∫ x in levels, form f w v u x) - 2*linear f w u 0 * average (ρ f w v) u := by
  have he (x : ℝ) : ρ f w v x * quadraticRate f w u x =
      form f w v u x - 2*linear f w u 0*(ρ f w v x*u x) := by
    unfold form quadraticRate rate
    ring
  unfold average
  simp_rw [he]
  rw [integral_sub (h.form_int hs) ((h.first_int hs).const_mul _),integral_const_mul]

theorem variance_cont (hp : Past f w H G) :
    ContinuousOn (fun t => variance (ρ f w v) (H t)) (Iic 0) :=
  (h.second_time hp).1.sub (((h.first_time hp).1.pow 2).div_const _)

theorem variance_rate (hp : Past f w H G) (ht : t < 0) :
    HasDerivAt (fun s => variance (ρ f w v) (H s)) (∫ x in levels, form f w v (H t) x) t := by
  obtain ⟨C,_,hs⟩ := hp.slices
  have h₁ := (h.first_time hp).2 t ht
  have h₂ := (h.second_time hp).2 t ht
  refine (h₂.fun_sub ((h₁.pow 2).div_const (mass (ρ f w v)))).congr_deriv ?_
  rw [h.rate_average (hs t ht.le),h.quadratic_average (hs t ht.le)]
  have hm := h.mass_pos
  norm_num
  field_simp
  <;> ring

theorem variance_max (hs : Slice u g C) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x ∈ levels, ρ f w v x ≤ M) :
    variance (ρ f w v) u ≤ M*(121*C^2*(∫ x in levels, size x^2)) := by
  refine (h.variance_bound hs hb).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  rw [← integral_const_mul]
  exact setIntegral_mono_on hs.square_integrable (size_sq_integrable.const_mul _)
    measurableSet_Ico (fun _ hx => hs.height_sq hx)

theorem variance_vanish (hp : Past f w H G) (ht : t ∈ Iic (0:ℝ)) :
    variance (ρ f w v) (H t) = 0 := by
  obtain ⟨M,hM,hb⟩ := h.rho_bound
  obtain ⟨C,hC,hs⟩ := hp.slices
  obtain ⟨_,_,hz⟩ := hp.2
  refine past_decay (H := fun s => variance (ρ f w v) (H s)) (t := t)
    (D := fun s => ∫ x in levels, form f w v (H s) x) (h.variance_cont hp)
    (fun _ hr => h.variance_rate hp hr) (fun _ hr => h.variance_nonneg (hs _ hr))
    (fun _ hr => h.variance_max (hs _ hr) hM hb)
    (show 0 < (3/1000)/M by positivity) ?_ ht
  intro r hr
  have hc : (∫ x in levels, form f w v (H r) x) ≤
      -(3/1000)*(∫ x in levels, square (H r) x) :=
    h.coercive (hs r hr.le) (hz r hr.le).2.2.1
  apply hc.trans
  conv_rhs => rw [← neg_div,div_mul_eq_mul_div]
  rw [le_div_iff₀ hM]
  linarith only [h.variance_bound (hs r hr.le) hb]

theorem past_zero (hp : Past f w H G) (ht : t ∈ Iic (0:ℝ)) (hy : y ∈ levels) :
    H t y = 0 := by
  obtain ⟨_,_,hs⟩ := hp.slices
  obtain ⟨_,_,hz⟩ := hp.2
  exact h.variance_zero (hs t ht) (hz t ht).2.2.1 (h.variance_vanish hp ht) hy

end Law

end Reset

end PeriodicFronts

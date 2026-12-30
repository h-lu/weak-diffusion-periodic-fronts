module
public import Solutions.SpatialVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform derivative bounds for both weighted moments on the infinite past
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Green
variable {u v g : ℝ → ℝ} {C : ℝ}
variable {H G : ℝ → ℝ → ℝ}

def rate (f : Shape) (w u : ℝ → ℝ) (x : ℝ) := linear f w u x - linear f w u 0
def quadraticRate (f : Shape) (w u : ℝ → ℝ) (x : ℝ) := 2*u x*rate f w u x

theorem rate_at (hp : Past f w H G) (ht : t ≤ 0) (hx : x ∈ levels) :
    HasDerivWithinAt (fun r => H r x) (rate f w (H t) x) (Iic 0) t := by
  obtain ⟨_,_,h⟩ := hp.2
  exact ((h t ht).2.2.2 x hx).2.2.2.2

namespace Law
variable (h : Law d f w v)
include h

theorem variance_bound (hs : Slice u g C) {M : ℝ} (hb : ∀ x ∈ levels, ρ f w v x ≤ M) :
    variance (ρ f w v) u ≤ M*(∫ x in levels, square u x) := by
  refine (sub_le_self _ (div_nonneg (sq_nonneg _) h.mass_pos.le)).trans ?_
  rw [← integral_const_mul]
  exact setIntegral_mono_on (h.second_int hs) (hs.square_integrable.const_mul _)
    measurableSet_Ico (fun _ hx => mul_le_mul_of_nonneg_right (hb _ hx) (sq_nonneg _))

theorem rate_cont (hs : Slice u g C) : ContinuousOn (rate f w u) levels :=
  (h.linear_cont hs.domain).sub continuousOn_const

theorem rate_bound (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ u g : ℝ → ℝ, Slice u g C →
      ∀ x ∈ levels, |rate f w u x| ≤ D*size x := by
  obtain ⟨D,hD,hd⟩ := h.linear_bound hC
  refine ⟨2*D,by positivity,fun u g hs x hx => ?_⟩
  have h₀ := hd u g hs 0 zero_level
  rw [size,power,sub_zero,Real.one_rpow,mul_one] at h₀
  exact (abs_sub _ _).trans (by
    linarith only [h₀,hd u g hs x hx,mul_le_mul_of_nonneg_left (size_one hx) hD.le])

theorem weighted_time {F R : ℝ → ℝ → ℝ} {A D : ℝ}
    (hc : ∀ t ≤ 0, ContinuousOn (F t) levels)
    (hr : ∀ t ≤ 0, ContinuousOn (R t) levels)
    (ha : ∀ t ≤ 0, ∀ x ∈ levels, |F t x| ≤ A*size x^2)
    (hb : ∀ t ≤ 0, ∀ x ∈ levels, |R t x| ≤ D*size x^2)
    (hd : ∀ t ≤ 0, ∀ x ∈ levels,
      HasDerivWithinAt (fun s => F s x) (R t x) (Iic 0) t) :
    ContinuousOn (fun t => average (ρ f w v) (F t)) (Iic 0) ∧
    ∀ t < 0, HasDerivAt (fun s => average (ρ f w v) (F s)) (average (ρ f w v) (R t)) t := by
  obtain ⟨M,hM,hm⟩ := h.rho_bound
  refine past_integral (F := fun t x => ρ f w v x * F t x)
    (G := fun t x => ρ f w v x * R t x) (P := M*A) (R := M*D)
    (fun _ ht => h.rho_cont.mul (hc _ ht)) (fun _ ht => h.rho_cont.mul (hr _ ht))
    ?_ ?_ (fun _ ht _ hx => (hd _ ht _ hx).const_mul _)
  · intro t ht x hx
    rw [abs_mul,abs_of_pos (h.positive hx),mul_assoc]
    exact mul_le_mul (hm _ hx) (ha _ ht _ hx) (abs_nonneg _) hM.le
  intro t ht x hx
  rw [abs_mul,abs_of_pos (h.positive hx),mul_assoc]
  exact mul_le_mul (hm _ hx) (hb _ ht _ hx) (abs_nonneg _) hM.le

theorem first_time (hp : Past f w H G) :
    ContinuousOn (fun t => average (ρ f w v) (H t)) (Iic 0) ∧
    ∀ t < 0, HasDerivAt (fun s => average (ρ f w v) (H s))
      (average (ρ f w v) (rate f w (H t))) t := by
  obtain ⟨C,hC,hs⟩ := hp.slices
  obtain ⟨D,hD,hd⟩ := h.rate_bound hC
  exact h.weighted_time (R := fun t => rate f w (H t)) (A := 11*C) (D := D)
    (fun t ht => (hs t ht).regular.cont) (fun t ht => h.rate_cont (hs t ht))
    (fun t ht _ hx => ((hs t ht).height hx).trans
      (mul_le_mul_of_nonneg_left (size_le_square hx) (by positivity)))
    (fun t ht _ hx => (hd _ _ (hs t ht) _ hx).trans
      (mul_le_mul_of_nonneg_left (size_le_square hx) hD.le))
    (fun _ ht _ hx => rate_at hp ht hx)

theorem second_time (hp : Past f w H G) :
    ContinuousOn (fun t => average (ρ f w v) (square (H t))) (Iic 0) ∧
    ∀ t < 0, HasDerivAt (fun s => average (ρ f w v) (square (H s)))
      (average (ρ f w v) (quadraticRate f w (H t))) t := by
  obtain ⟨C,hC,hs⟩ := hp.slices
  obtain ⟨D,hD,hd⟩ := h.rate_bound hC
  refine h.weighted_time (F := fun t => square (H t)) (R := fun t => quadraticRate f w (H t))
    (A := 121*C^2) (D := 2*(11*C)*D) (fun t ht => (hs t ht).regular.square.cont)
    (fun t ht => (continuousOn_const.mul (hs t ht).regular.cont).mul (h.rate_cont (hs t ht)))
    ?_ ?_ ?_
  · intro t ht x hx
    rw [square,abs_of_nonneg (sq_nonneg _)]
    exact (hs t ht).height_sq hx
  · intro t ht x hx
    have hx' := size_pos hx
    rw [quadraticRate,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((hs t ht).height hx) (by norm_num))
      (hd _ _ (hs t ht) x hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  intro t ht x hx
  refine ((rate_at hp ht hx).pow 2).congr_deriv ?_
  norm_num [quadraticRate]

end Law

end Reset

end PeriodicFronts

module
public import Solutions.ObservationFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine interpolation of both signed estimates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary Green TraceCost TrialFlow Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def Allows (H X C x V : ℝ) :=
  ∀ ⦃a b T : ℝ⦄, 0 ≤ T → a^2+b^2 ≤ T^2 → upper a b (C*T) H X x ≤ V*T

theorem Fits.allows (h : Fits H X C x V) : Allows H X C x V :=
  fun _ _ _ hT hn => fit_upper h hT hn

theorem Allows.weaken (h : Allows H X C x V) (hx : y ≤ x) (hV : V ≤ v) :
    Allows H X C y v :=
  fun _ _ _ hT hn => (upper_mono _ _ _ _ _ hx).trans
    ((h hT hn).trans (mul_le_mul_of_nonneg_right hV hT))

theorem interpolate {m' : ℝ} (h : Allows H X C l a) (h' : Allows H X C r b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    (hx : x ≤ u*l+v*r) (ht : u*a+v*b ≤ m') : Allows H X C x m' := by
  intro i j n hn hij
  have hi := add_le_add (mul_le_mul_of_nonneg_left (h hn hij) hu)
    (mul_le_mul_of_nonneg_left (h' hn hij) hv)
  refine (upper_mono i j (C*n) H X hx).trans ?_
  unfold upper at hi ⊢
  linarith only [hi,congrArg (fun s => s * charge i j (C*n) H X 0) hs,
    mul_le_mul_of_nonneg_right ht hn]

theorem line {β : ℝ} (h : Fits H X C l a) (h' : Fits H X C r (a+b*z))
    (hp : 0 < z) (hy : y ∈ Icc 0 z) (he : r = l+β*z) (hx : x ≤ l+β*y) :
    Allows H X C x (a+b*y) := by
  have hs : 0 ≤ 1-y/z := sub_nonneg.mpr ((div_le_one hp).mpr hy.2)
  refine interpolate h.allows h'.allows hs (div_nonneg hy.1 hp.le) (by ring) ?_ ?_
  · rw [he]
    exact hx.trans_eq (by field_simp; ring)
  exact le_of_eq (by field_simp; ring)

theorem Family.oriented (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
    (hy : y ∈ levels) (hl : 0 < p) (hr : 0 < q)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ p * (B y * reach f)) (hv' : v ≤ q * (B y * reach f))
    (hs : Allows H X C (ShareBound.average u v) V) :
    (∫ t in p..q, (TrialFlow.trial d f w).response t y) ≤
      |q-p| * V * (TrialFlow.trial d f w).Ni := by
  obtain ⟨a,b,hn,h₁,h₂⟩ := h.pair
  have hi := Ni_nonneg d f w
  have h₀ := mul_nonneg h.gap hi
  have hj := ShareBound.oriented hf hw h₁ h₂ h.positive h.extent h₀ ((le_abs_self _).trans h.error)
    h₀ ((neg_le_abs _).trans h.error) hy hl hr hu hv hu' hv'
  refine hj.trans ((add_le_add (mul_le_mul_of_nonneg_left (hs hi hn) (le_max_right _ _))
    (mul_le_mul_of_nonneg_left (hs hi ((add_comm _ _).le.trans hn))
      (le_max_right _ _))).trans_eq ?_)
  rcases le_total p q with h'|h'
  · rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h'),abs_of_nonneg (sub_nonneg.mpr h')]
    ring
  rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h'),abs_of_nonpos (sub_nonpos.mpr h')]
  ring

end ObservationRate

end PeriodicFronts

module
public import Solutions.EarlyCentre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The central lower barrier for the inverse slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

def centreD (y : ℝ) := 99/100 - y^2
def centreU (r y : ℝ) := 1/1000000 + r*centreD y
def centreTol : ℝ := 1/10000000000

variable {r u w P v z : ℝ}

theorem centreD_bounds (hy : y ∈ Icc (-testLevel) testLevel) :
    centreD y ∈ Icc (99/10000:ℝ) 1 := by
  unfold centreD
  unfold testLevel at hy
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]

theorem centreU_bounds (hr : |r| ≤ centreTol) (hy : y ∈ Icc (-testLevel) testLevel) :
    centreU r y ∈ Icc (9999/10000000000:ℝ) (10001/10000000000) := by
  have hd := centreD_bounds hy
  have hh := abs_le.mp (show |r*centreD y| ≤ centreTol by
    rw [abs_mul,abs_of_pos (show 0 < centreD y by linarith [hd.1])]
    exact (mul_le_of_le_one_right (abs_nonneg r) hd.2).trans hr)
  unfold centreU
  unfold centreTol at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem centre_contact_algebra (hy : y ∈ Icc (-testLevel) testLevel)
    (hr : |r| ≤ centreTol) (hp : |v| ≤ 995000) (hP : P ≤ 995000)
    (h₁ : -2*r*y*v + centreU r y * w + 2*y = 0)
    (h₂ : -2*r*v-4*r*y*w+centreU r y*z+2 ≤ 0) :
    z < -2*P := by
  have hu := centreU_bounds hr hy
  have hx : |y| ≤ 1 := abs_le.mpr (Icc_subset_Icc (neg_le_neg test_mem.2.le) test_mem.2.le hy)
  have h₀ : 0 < centreU r y := by linarith [hu.1]
  have hv : |r*v| ≤ centreTol * 995000 := by
    rw [abs_mul]
    exact mul_le_mul hr hp (abs_nonneg _) (by norm_num [centreTol])
  have hw : |w| ≤ 3000000 := by
    have hh : |centreU r y*w| ≤ 2 * (centreTol*995000+1) := by
      rw [show centreU r y*w = 2*y*(r*v-1) by linarith only [h₁],abs_mul,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
      · linarith only [hx]
      exact (abs_sub _ _).trans (add_le_add hv (by norm_num))
    rw [abs_mul,abs_of_pos h₀] at hh
    unfold centreTol at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hu.1 (abs_nonneg w)]
  have he : |r*y*w| ≤ centreTol * 3000000 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hx).trans hr) hw
      (abs_nonneg _) (by norm_num [centreTol])
  by_contra! hz
  have hl := mul_le_mul_of_nonneg_left (show (-1990000:ℝ) ≤ z by linarith) h₀.le
  unfold centreTol at hv he
  linarith only [h₂,(abs_le.mp hv).2,(abs_le.mp he).2,hl,hu.2]

theorem centre_contact {p : ℝ → ℝ} (hd : ContDiffAt ℝ ∞ p y)
    (hy : y ∈ Icc (-testLevel) testLevel) (hr : |r| ≤ centreTol)
    (hp : |p y| ≤ 995000) (hP : p 0 ≤ 995000)
    (hm : IsLocalMax (fun x => centreU r x * p x - centreD x) y) :
    deriv (deriv p) y < -2*p 0 := by
  let g (x : ℝ) := -2*r*x*p x + centreU r x * deriv p x - -2*x
  have hD (x : ℝ) : HasDerivAt centreD (-2*x) x :=
    (((hasDerivAt_id' x).fun_pow 2).const_sub _).congr_deriv (by ring)
  have hU (x : ℝ) : HasDerivAt (centreU r) (-2*r*x) x :=
    (((hD x).const_mul r).const_add _).congr_deriv (by ring)
  have h₀ : ContDiffAt ℝ 1 p y := hd.of_le (by simp)
  have he : ∀ᶠ x in 𝓝 y, HasDerivAt (fun x => centreU r x * p x - centreD x) (g x) x := by
    filter_upwards [h₀.eventually (by simp)] with x hx
    exact ((hU x).fun_mul (hx.differentiableAt (by simp)).hasDerivAt).fun_sub (hD x)
  have hv := (hd.differentiableAt (by simp)).hasDerivAt
  have hw := ((smooth_derivAt hd).differentiableAt (by simp)).hasDerivAt
  have hg : HasDerivAt g (-2*r*p y-4*r*y*deriv p y+centreU r y*deriv (deriv p) y+2) y := by
    have hi := hasDerivAt_id' y
    refine ((((hi.const_mul (-2*r)).fun_mul hv).fun_add
      ((hU y).fun_mul hw)).fun_sub (hi.const_mul (-2))).congr_deriv ?_
    ring
  obtain ⟨h₁,h₂⟩ := spatial_max_sign hm he hg
  unfold g at h₁
  exact centre_contact_algebra (w := deriv p y) hy hr hp hP (by linarith only [h₁]) h₂

end PeriodicFronts


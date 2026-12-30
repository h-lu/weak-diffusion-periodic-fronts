module
public import Solutions.RadialWallJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Derivative and curvature inequalities for the signed comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

def test (δ L : ℝ) (g f : Shape) (x : ℝ) :=
  anchored g.u x - anchored f.u x - x*(L+δ*wall x)

def testSlope (δ L : ℝ) (g f : Shape) (x : ℝ) :=
  g.u x - f.u x - (L+δ*jet x)

theorem test_id (δ L : ℝ) (g f : Shape) (x : ℝ) :
    test δ L g f x = x*(below δ g f x - L) := by
  rw [test,primitive_eq,primitive_eq,below]
  ring

theorem test_deriv (hg : RegularSlope g.u) (hf : RegularSlope f.u)
    (hx : x ∈ radii) : HasDerivAt (test δ L g f) (testSlope δ L g f x) x := by
  have ho := levels_open (inc hx)
  refine (((level_primitive_deriv hg.smooth.continuousOn ho).fun_sub
    (level_primitive_deriv hf.smooth.continuousOn ho)).fun_sub
      ((hasDerivAt_id' x).fun_mul (((wall_deriv (inc hx)).const_mul δ).const_add L))).congr_deriv ?_
  rw [testSlope,jet]
  ring

theorem test_second (hg : RegularSlope g.u) (hf : RegularSlope f.u) (hx : x ∈ radii) :
    HasDerivAt (testSlope δ L g f) (deriv g.u x - deriv f.u x - δ*(x*lap x)) x :=
  ((slope_diff hg (levels_open (inc hx))).fun_sub
    (slope_diff hf (levels_open (inc hx)))).fun_sub (((jet_deriv hx).const_mul δ).const_add L)

theorem Peak.contact (p : Peak δ g f x) (hx : x ∈ radii) :
    IsLocalMax (test δ (below δ g f x) g f) x := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [test_id,test_id,sub_self,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hy.1.le (sub_nonpos.mpr (p.bound y (inc hy)))

theorem Slide.control (p : Slide k M δ g f x m)
    (hg : RegularSlope g.u) (hf : RegularSlope f.u) (hδ : 0 < δ) :
    m + δ * push k x ≤ g.u x - f.u x ∧
    deriv g.u x / x - deriv f.u x / x ≤ δ * lap x := by
  have hx := p.peak.inside hg hf hδ
  obtain ⟨h₁,h₂⟩ := spatial_max_sign (p.peak.contact hx)
    ((isOpen_Ioo.eventually_mem hx).mono fun _ hy => test_deriv hg hf hy)
    (test_second hg hf hx)
  unfold testSlope at h₁
  constructor
  · unfold push
    linarith only [p.margin,h₁]
  rw [← sub_div,div_le_iff₀ hx.1]
  linarith only [h₂]

end Radial

end PeriodicFronts

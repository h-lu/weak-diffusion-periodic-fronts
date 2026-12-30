module
public import Solutions.TwinObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalization at positive amplitude and Green reconstruction of the potential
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

def mode (H : Coupling d) (t x : ℝ) := H.diff t x/H.amp
def first (H : Coupling d) (t : ℝ) := anchored (H.mode t)
def height (H : Coupling d) (t : ℝ) := shapePotential (H.mode t)
def ns (H : Coupling d) (t : ℝ) := H.ds t/H.amp
def nE (H : Coupling d) (t : ℝ) := H.dE t/H.amp
def nr (H : Coupling d) (t : ℝ) := H.dr t/H.amp
def nl (H : Coupling d) (t : ℝ) := H.lam t/H.amp
def nB (H : Coupling d) (t : ℝ) := (B (H.Q.z (H.f t))-B (H.P.z t))/H.amp
def nz (H : Coupling d) (t : ℝ) := (H.Q.z (H.f t)-H.P.z t)/H.amp

theorem first_eq (H : Coupling d) (t x : ℝ) :
    H.first t x = anchored (H.diff t) x/H.amp := by
  unfold first anchored mode
  rw [intervalIntegral.integral_div]

theorem height_eq (H : Coupling d) (t x : ℝ) :
    H.height t x = shapePotential (H.diff t) x/H.amp := by
  have he : anchored (H.mode t) = fun y => anchored (H.diff t) y/H.amp :=
    funext (H.first_eq t)
  unfold height shapePotential
  rw [he]
  unfold anchored
  rw [intervalIntegral.integral_div,div_mul_eq_mul_div]

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem mode_smooth (t : ℝ) : Mix.Smooth (H.mode t) :=
  (h₀.diff_smooth t).div_const _

theorem mode_point (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ openLevels) :
    |H.mode t x| ≤ 2*B x^(-(5:ℝ)/4) := by
  have hh := h₀.density t hx
  have hp := B_pos hx
  rw [abs_mul,abs_of_pos hp] at hh
  have he : Mix.power light x = B x*B x^(-(5:ℝ)/4) := by
    rw [show B x*B x^(-(5:ℝ)/4) = B x^(1+(-(5:ℝ)/4)) by
      rw [Real.rpow_add hp,Real.rpow_one]]
    norm_num [Mix.power,light]
  rw [he] at hh
  rw [mode,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

theorem green_source (ha : 0 < H.amp) (t : ℝ) : Green.Source (H.mode t) 2 := by
  refine ⟨by norm_num,?_,fun _ hx => h₀.mode_point ha t (levels_open hx)⟩
  simp only [mode,← mul_div_assoc]
  exact (h₀.slice t).1.centered.1.div_const _

theorem green (ha : 0 < H.amp) (t : ℝ) : Green.Slice (H.height t) (H.mode t) 2 := by
  have hs := h₀.green_source ha t
  refine ⟨hs,fun _ hx => (shapePotential_smooth (h₀.mode_smooth t)).contDiffAt
    (isOpen_Ioo.mem_nhds (levels_open hx)),fun x hx => ?_⟩
  have h₁ : Green.prior (H.mode t) x = H.first t x := by
    rw [Green.prior,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1]
    rfl
  have h₂ : Green.after (H.mode t) x = Green.after (H.diff t) x/H.amp := by
    simp only [Green.after,mode,← mul_div_assoc,integral_div]
  rw [hs.representation hx,Green.value,h₁,h₂,H.first_eq,H.height_eq]
  have hp := B_pos (levels_open hx)
  field_simp
  linarith only [(h₀.slice t).1.representation hx]

end Good

end Coupling

end Twin

end PeriodicFronts

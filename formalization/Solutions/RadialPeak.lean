module
public import Solutions.RadialGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Localization at both ends for the penalized difference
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

def below (δ : ℝ) (g f : Shape) (x : ℝ) := radial g x - radial f x - δ*wall x

structure Peak (δ : ℝ) (g f : Shape) (x : ℝ) : Prop where
  level : x ∈ levels
  bound : ∀ y ∈ levels, below δ g f y ≤ below δ g f x

theorem below_center (hg : RegularSlope g.u) (hf : RegularSlope f.u) (δ : ℝ) :
    HasDerivAt (below δ g f) δ 0 := by
  refine (((radial_center hg).fun_sub (radial_center hf)).fun_sub
    ((wall_deriv zero_level).const_mul δ)).congr_deriv ?_
  simp [wallSlope,distance_zero]

theorem Peak.inside (p : Peak δ g f x) (hg : RegularSlope g.u) (hf : RegularSlope f.u)
    (hδ : 0 < δ) : x ∈ radii := by
  refine ⟨lt_of_le_of_ne p.level.1 ?_,p.level.2⟩
  rintro rfl
  have he := (below_center hg hf δ).hasDerivWithinAt (s := Ioi (0:ℝ))
  apply hδ.not_ge
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp he)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (p.bound r (inc hr)))
    (sub_nonneg.mpr hr.1.le)

theorem delta_growth (hg : Readout d k M g) (hf : Readout d k M f) (hx : x ∈ levels) :
    radial g x - radial f x ≤ 4*M*(1+distance x) := by
  linarith only [le_abs_self (radial g x),neg_le_abs (radial f x),
    radial_growth hg hx,radial_growth hf hx]

theorem below_bound (hg : Readout d k M g) (hf : Readout d k M f) (hδ : 0 < δ)
    (hb : b ∈ levels) (hx : x ∈ Icc 0 b) :
    below δ g f x ≤ 4*M*(1+distance b) := by
  have hy : x ∈ levels := ⟨hx.1,hx.2.trans_lt hb.2⟩
  have hu := distance_inc.monotoneOn hy hb hx.2
  unfold below
  linarith only [delta_growth hg hf hy,mul_pos hδ (wall_pos hy),
    mul_le_mul_of_nonneg_left hu (hf.read _ low_band).M_pos.le]

theorem outside (hg : Readout d k M g) (hf : Readout d k M f) (hδ : 0 < δ)
    (hx : x ∈ levels) (h₁ : 1 ≤ distance x) (h₂ : 12*M+δ ≤ δ*distance x) :
    below δ g f x ≤ below δ g f 0 := by
  have h0 := delta_growth hf hg zero_level
  rw [distance_zero] at h0
  rw [below,below,wall_zero,wall]
  linarith only [h0,delta_growth hg hf hx,mul_le_mul_of_nonneg_right h₂ (distance_nonneg hx),
    mul_le_mul_of_nonneg_left h₁ (hf.read _ low_band).M_pos.le,
    mul_le_mul_of_nonneg_left h₁ hδ.le,mul_le_mul_of_nonneg_left hx.2.le hδ.le]

theorem endpoint (M : ℝ) (hδ : 0 < δ) :
    ∃ b ∈ levels, ∀ x ∈ levels, b < x → 1 ≤ distance x ∧ 12*M+δ ≤ δ*distance x := by
  obtain ⟨b,hb,h₁,h₂⟩ := ((show ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ levels from
    Ico_mem_nhdsLT zero_lt_one).and
    ((distance_tendsto.eventually (eventually_ge_atTop 1)).and
      (distance_tendsto.eventually (eventually_ge_atTop ((12*M+δ)/δ))))).exists
  refine ⟨b,hb,fun x hx hbx => ?_⟩
  have he := distance_inc.monotoneOn hb hx hbx.le
  exact ⟨h₁.trans he,(div_le_iff₀' hδ).mp (h₂.trans he)⟩

end Radial

end PeriodicFronts

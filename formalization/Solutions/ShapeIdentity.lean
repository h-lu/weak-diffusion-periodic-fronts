module
public import Solutions.SampleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Identification of an arbitrary valid shape from its potential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {f g : Shape} {s : ℝ}

namespace Plan.Shape

def evenSlope (f : Shape) (y : ℝ) := f.u |y|

theorem evenSlope_eq (f : Shape) (hy : y ∈ levels) : f.evenSlope y = f.u y := by
  rw [evenSlope,abs_of_nonneg hy.1]

theorem M_even (f : Shape) (y : ℝ) : f.M (-y) = f.M y := by
  rw [M,abs_neg,M]

theorem M_abs (f : Shape) (y : ℝ) : f.M |y| = f.M y := by
  rw [M,abs_abs,M]

namespace Valid
variable (h : f.Valid d)
include h

theorem frozen_at (hs : s ∈ band) :
    (∀ y ∈ levels, 0 < B y*(f.u y+f.r s)) ∧
    IntegrableOn (frozenInverse f.u f.r s) levels ∧
    f.r s = 2*(∫ y in levels, frozenInverse f.u f.r s y) ∧ f.z s ∈ levels ∧
    frozenInverse f.u f.r s (f.z s) = |d| ∧
    HasDerivWithinAt f.r (f.j s) band s := by
  obtain ⟨_,_,_,_,_,_,_,_,hk,_,hv⟩ := h.1
  obtain ⟨hb,hi,hr,hz,he,_,hd⟩ := hv s hs
  exact ⟨fun y hy => hk.trans_le (hb _ hy).1,hi,hr,hz,he,hd⟩

theorem level (hs : s ∈ band) : f.z s ∈ levels := (h.frozen_at hs).2.2.2.1

theorem active (hs : s ∈ band) :
    B (f.z s)*(f.M (f.z s)+f.r s)-2*(1-f.z s)*|d| = s-floorS d :=
  (h.2.2 s hs _ (h.level hs)).2.2.mpr rfl

theorem slope_cont : ContinuousOn f.evenSlope openLevels :=
  h.1.1.comp continuous_abs.continuousOn (fun _ hy => ⟨abs_nonneg _,abs_lt.mpr hy⟩)

theorem position (s : ℝ) : EqOn (frozenInverse f.u f.r s)
    (shapePosition f.evenSlope (f.r s)) levels := by
  intro y hy
  have hi := level_integral h.slope_cont (levels_open hy)
  have he : (∫ v in Ico 0 y, f.u v+f.r s) = ∫ v in Ico 0 y, f.evenSlope v+f.r s := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro v hv
    dsimp only
    rw [f.evenSlope_eq ⟨hv.1,hv.2.trans hy.2⟩]
  rw [frozenInverse,he,shapePosition,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hy.1,intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm y]
  rfl

theorem profile (hy : y ∈ openLevels) : f.M y = shapePotential f.evenSlope y := by
  obtain ⟨_,hi,hr,_⟩ := h.frozen_at low_band
  rw [M,potential_cost h.slope_cont (h.position sLow) hi hr ⟨abs_nonneg _,abs_lt.mpr hy⟩]
  exact shapePotential_even (fun z _ => by simp [evenSlope]) hy

theorem anchored_profile (hy : y ∈ openLevels) :
    -B y*f.M y/2 = anchored (anchored f.evenSlope) y := by
  rw [h.profile hy,shapePotential]
  have hb := B_pos hy
  field_simp

theorem primitive_eq (hg : g.Valid d) (he : EqOn f.M g.M levels) (hy : y ∈ openLevels) :
    anchored f.evenSlope y = anchored g.evenSlope y := by
  have ha : anchored (anchored f.evenSlope) =ᶠ[𝓝 y] anchored (anchored g.evenSlope) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
    rw [← h.anchored_profile hx,← hg.anchored_profile hx,← f.M_abs x,
      he ⟨abs_nonneg _,abs_lt.mpr hx⟩,g.M_abs]
  exact (level_primitive_deriv (primitive_cont h.slope_cont) hy).unique
    ((level_primitive_deriv (primitive_cont hg.slope_cont) hy).congr_of_eventuallyEq ha)

theorem same (hg : g.Valid d) (he : EqOn f.M g.M levels) : SameShape f g := by
  have hr {a b : Shape} (ha : a.Valid d) (hb : b.Valid d) (h₀ : EqOn a.M b.M levels)
      (s : ℝ) (hs : s ∈ band) : b.r s ≤ a.r s := by
    have ht := (hb.2.2 _ hs _ (ha.level hs)).2.1
    rw [← h₀ (ha.level hs),← ha.active hs,sub_le_sub_iff_right] at ht
    exact le_of_add_le_add_left (le_of_mul_le_mul_left ht (B_pos (levels_open (ha.level hs))))
  have hr' : EqOn f.r g.r band := fun s hs =>
    le_antisymm (hr hg h he.symm _ hs) (hr h hg he _ hs)
  refine ⟨he,fun y hy => ?_,hr',fun s hs => ?_⟩
  · have ht : anchored f.evenSlope =ᶠ[𝓝 y] anchored g.evenSlope :=
      (isOpen_Ioo.eventually_mem (levels_open hy)).mono fun _ hx => h.primitive_eq hg he hx
    rw [← f.evenSlope_eq hy,← g.evenSlope_eq hy]
    exact (level_primitive_deriv h.slope_cont (levels_open hy)).unique
      ((level_primitive_deriv hg.slope_cont (levels_open hy)).congr_of_eventuallyEq ht)
  apply (hg.2.2 _ hs _ (h.level hs)).2.2.mp
  rw [← he (h.level hs),← hr' hs,h.active hs]

end Valid
end Plan.Shape
end PeriodicFronts

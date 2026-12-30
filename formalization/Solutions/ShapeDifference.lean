module
public import Solutions.TailAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A finite shape difference measured by the two actual active levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary

def offset (f g : Shape) (m s : ℝ) := m + f.r s - g.r s
def discrepancy (f g : Shape) (m y : ℝ) := m - f.M y + g.M y
def deficit (f g : Shape) (m : ℝ) :=
  anchored (fun y => m - f.evenSlope y + g.evenSlope y)

/-- All inequalities are on the actual open end. The translation m need
only bound the difference from above. -/
structure Aligned (d : ℝ) (f g : Shape) (m : ℝ) : Prop where
  left : f.Valid d
  right : g.Valid d
  order : ∀ y ∈ levels, f.u y - g.u y ≤ m
  distinct : ¬ SameShape f g

variable {f g : Shape} {m s : ℝ}

theorem level_coord (hy : y ∈ levels) :
    (∫ x in Ico y 1, x) = B y/2 := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.2.le,integral_id,one_pow,B]

theorem M_origin (f : Shape) : f.M 0 = 0 := by
  simp only [Shape.M,abs_zero,potential,B,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,
    div_one,levels,sub_self]

namespace Aligned
variable (h : Aligned d f g m)
include h

theorem position (hy : y ∈ levels) :
    deficit f g m y = offset f g m sLow * y - f.positionAt sLow y + g.positionAt sLow y := by
  rw [Shape.positionAt,Shape.positionAt,h.left.position sLow hy,h.right.position sLow hy]
  have hf := level_integral h.left.slope_cont (levels_open hy)
  have hg := level_integral h.right.slope_cont (levels_open hy)
  unfold deficit shapePosition anchored offset
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hf) hg,
    intervalIntegral.integral_sub intervalIntegrable_const hf,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]
  ring

theorem increasing : IncreasingTail (deficit f g m) := by
  have hv : ContinuousOn (fun y => m-f.evenSlope y+g.evenSlope y) openLevels :=
    (continuousOn_const.sub h.left.slope_cont).add h.right.slope_cont
  have hd (y : ℝ) (hy : y ∈ levels) :
      HasDerivAt (deficit f g m) (m-f.u y+g.u y) y := by
    have he := level_primitive_deriv hv (levels_open hy)
    rw [f.evenSlope_eq hy,g.evenSlope_eq hy] at he
    exact he
  refine ⟨?_,by simp [deficit,anchored],?_⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun _ hy => (hd _ hy).continuousAt.continuousWithinAt)
      (fun _ hy => (hd _ (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hi := interior_subset hy
    rw [(hd _ hi).deriv]
    linarith only [h.order y hi]
  have hi : IntegrableOn (fun y => offset f g m sLow*y) levels :=
    ((continuous_const.mul continuous_id').continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set Ico_subset_Icc_self
  exact ((hi.sub (h.left.frozen_at low_band).2.1).add (h.right.frozen_at low_band).2.1).congr_fun
    (fun _ hy => (h.position hy).symm) measurableSet_Ico

theorem kernel (hy : y ∈ levels) :
    B y * discrepancy f g m y = 2 * tail (deficit f g m) y := by
  have hi : Ico y 1 ⊆ levels := Ico_subset_Ico_left hy.1
  obtain ⟨_,hf,hr,_⟩ := h.left.frozen_at low_band
  obtain ⟨_,hg,ht,_⟩ := h.right.frozen_at low_band
  have hc : IntegrableOn (fun x => offset f g m sLow*x) (Ico y 1) :=
    ((continuous_const.mul continuous_id').continuousOn.integrableOn_compact
      (isCompact_Icc (a := y) (b := 1))).mono_set Ico_subset_Icc_self
  have he : tail (deficit f g m) y =
      ∫ x in Ico y 1, offset f g m sLow*x - frozenInverse f.u f.r sLow x +
        frozenInverse g.u g.r sLow x :=
    setIntegral_congr_fun measurableSet_Ico (fun _ hx => h.position (hi hx))
  have hsub : IntegrableOn (fun x => offset f g m sLow*x - frozenInverse f.u f.r sLow x)
      (Ico y 1) := hc.sub (hf.mono_set hi)
  rw [he,integral_add hsub (hg.mono_set hi),
    integral_sub hc (hf.mono_set hi),integral_const_mul,level_coord hy]
  unfold discrepancy offset Shape.M potential
  rw [abs_of_nonneg hy.1,hr,ht]
  have hb := B_pos (levels_open hy)
  field_simp
  ring

theorem nonzero : ∃ x ∈ levels, 0 < deficit f g m x := by
  by_contra! hn
  have hm (y : ℝ) (hy : y ∈ levels) : discrepancy f g m y = 0 := by
    have he : tail (deficit f g m) y = 0 := by
      have hh : EqOn (deficit f g m) (fun _ => (0:ℝ)) (Ico y 1) := by
        intro x hx
        have hv : x ∈ levels := ⟨hy.1.trans hx.1,hx.2⟩
        exact le_antisymm (hn x hv) (h.increasing.nonneg hv)
      rw [tail,setIntegral_congr_fun measurableSet_Ico hh]
      simp
    have hi := h.kernel hy
    rw [he,mul_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left (B_pos (levels_open hy)).ne'
  have ha := hm 0 zero_level
  rw [discrepancy,M_origin,M_origin] at ha
  apply h.distinct
  exact h.left.same h.right fun y hy => by
    have he := hm y hy
    unfold discrepancy at he
    linarith only [he,ha]

theorem positive (hy : y ∈ levels) : 0 < discrepancy f g m y := by
  apply pos_of_mul_pos_right _ (B_pos (levels_open hy)).le
  rw [h.kernel hy]
  exact mul_pos (by norm_num) (h.increasing.positive hy h.nonzero)

theorem sandwich (hs : s ∈ band) :
    discrepancy f g m (f.z s) ≤ offset f g m s ∧
      offset f g m s ≤ discrepancy f g m (g.z s) := by
  constructor
  · apply le_of_mul_le_mul_left _ (B_pos (levels_open (h.left.level hs)))
    unfold discrepancy offset
    linarith only [h.left.active hs,(h.right.2.2 _ hs _ (h.left.level hs)).2.1]
  apply le_of_mul_le_mul_left _ (B_pos (levels_open (h.right.level hs)))
  unfold discrepancy offset
  linarith only [h.right.active hs,(h.left.2.2 _ hs _ (h.right.level hs)).2.1]

theorem offset_pos (hs : s ∈ band) : 0 < offset f g m s :=
  (h.positive (h.left.level hs)).trans_le (h.sandwich hs).1

end Aligned
end Stationary
end PeriodicFronts

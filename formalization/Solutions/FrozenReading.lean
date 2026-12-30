module
public import Solutions.PhysicalPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Frozen observation data and recovery of the two improper mass integrals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {g : ℝ → ℝ} {k M s r z : ℝ}

structure RegularSlope (g : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g openLevels
  even : ∀ y ∈ openLevels, g (-y) = g y
  inc : MonotoneOn g levels

structure Reading (d k M : ℝ) (g : ℝ → ℝ) (s r z : ℝ) : Prop where
  pos : 0 < k
  radius : r ∈ Icc 0 M
  level : z ∈ levels
  cut : k ≤ B z
  slope : ∀ y ∈ levels, B y * (g y+r) ∈ Icc k M
  tail : ∀ y ∈ levels, 2*(1-y)*shapePosition g r y ≤ shapeCost g r y ∧
    shapeCost g r y ≤ 12*scaleBound d*arcWeight y
  crossing : shapePosition g r z = |d|
  observation : shapeCost g r z-2*(1-z)*|d| = s-floorS d

namespace Reading
variable (h : Reading d k M g s r z) (hs : RegularSlope g)
include h

theorem M_pos : 0 < M := h.pos.trans_le
  ((h.slope _ zero_level).1.trans (h.slope _ zero_level).2)

theorem lower (hy : y ∈ levels) : k ≤ g y+r := by
  have hh := (h.slope y hy).1
  have hv := pos_of_mul_pos_right (h.pos.trans_le hh) (B_pos (levels_open hy)).le
  exact hh.trans (mul_le_of_le_one_left hv.le (B_le_one y))

include hs

theorem position_inc : StrictMonoOn (shapePosition g r) levels := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun _ hy => (shapePosition_deriv hs.smooth.continuousOn r (levels_open hy)).continuousAt.continuousWithinAt)
  intro y hy
  have hi := interior_subset hy
  rw [(shapePosition_deriv hs.smooth.continuousOn r (levels_open hi)).deriv]
  exact h.pos.trans_le (h.lower hi)

theorem position_nn (hy : y ∈ levels) : 0 ≤ shapePosition g r y :=
  (shapePosition_zero g r).ge.trans ((h.position_inc hs).monotoneOn zero_level hy hy.1)

theorem tail_limit : Tendsto (shapeCost g r) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun y => (1-y)*shapePosition g r y) (𝓝[<] 1) (𝓝 0) := by
  have ht := (arcWeight_cont.continuousWithinAt (s := Iio 1) (x := 1)).tendsto.const_mul
    (12*scaleBound d)
  rw [show arcWeight 1 = 0 by norm_num [arcWeight,B],mul_zero] at ht
  have hi : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ levels :=
    Eventually.mono (Ioo_mem_nhdsLT zero_lt_one : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Ioo 0 1) fun _ hy =>
      Ioo_subset_Ico_self hy
  have he (y : ℝ) (hy : y ∈ levels) :=
    mul_nonneg (sub_nonneg.mpr hy.2.le) (h.position_nn hs hy)
  have hh : Tendsto (shapeCost g r) (𝓝[<] 1) (𝓝 0) :=
    squeeze_zero' (hi.mono fun _ hy => by linarith only [(h.tail _ hy).1,he _ hy])
      (hi.mono fun _ hy => (h.tail _ hy).2) ht
  exact ⟨hh,squeeze_zero' (hi.mono he) (hi.mono fun _ hy => by
    linarith only [(h.tail _ hy).1,he _ hy]) hh⟩

theorem position_mass :
    IntegrableOn (shapePosition g r) levels ∧
      r = 2*∫ x in levels, shapePosition g r x := by
  have ht := (h.tail_limit hs).1.neg.div_const 2
  rw [neg_zero,zero_div] at ht
  have he := integrate_level_deriv (f := shapePosition g r)
    (g := fun x => -shapeCost g r x/2) zero_level (fun _ hy =>
      ((shapeCost_deriv hs.smooth.continuousOn r (levels_open hy)).neg.div_const 2).congr_deriv
        (by ring)) (fun _ hy => h.position_nn hs hy) ht
  refine ⟨he.1,?_⟩
  rw [levels,he.2,shapeCost_zero]
  ring

theorem tail_mass (hy : y ∈ levels) :
    IntegrableOn (fun x => (1-x)*(g x+r)) (Ico y 1) ∧
    2*(∫ x in Ico y 1, (1-x)*(g x+r)) =
      shapeCost g r y - 2*(1-y)*shapePosition g r y := by
  let G := fun x => (1-x)*shapePosition g r x-shapeCost g r x/2
  have hd (x : ℝ) (hx : x ∈ levels) : HasDerivAt G ((1-x)*(g x+r)) x := by
    refine ((((hasDerivAt_id' x).const_sub 1).fun_mul
      (shapePosition_deriv hs.smooth.continuousOn r (levels_open hx))).fun_sub
        ((shapeCost_deriv hs.smooth.continuousOn r (levels_open hx)).div_const 2)).congr_deriv ?_
    ring
  obtain ⟨h₁,h₂⟩ := h.tail_limit hs
  have ht : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_div,sub_zero] using h₂.sub (h₁.div_const 2)
  have hi : Ico y 1 ⊆ levels := Ico_subset_Ico_left hy.1
  have he := integrate_level_deriv hy (fun _ hx => hd _ (hi hx)) (fun _ hx =>
    mul_nonneg (sub_nonneg.mpr hx.2.le) (h.pos.trans_le (h.lower (hi hx))).le) ht
  refine ⟨he.1,?_⟩
  rw [he.2]
  unfold G
  ring


theorem centered_mass : IntegrableOn (fun x => (1-x)*g x) levels ∧
    (∫ x in levels, (1-x)*g x) = 0 := by
  have hu : IntegrableOn (fun x : ℝ => 1-x) levels :=
    (continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ico_subset_Icc_self
  obtain ⟨ha,hb⟩ := h.tail_mass hs zero_level
  rw [shapeCost_zero,shapePosition_zero] at hb
  rw [show (fun x => (1-x)*g x) = fun x => (1-x)*(g x+r)-(1-x)*r from
    funext fun x => by ring]
  refine ⟨ha.sub (hu.mul_const r),?_⟩
  change IntegrableOn _ levels at ha
  rw [integral_sub ha (hu.mul_const r),integral_mul_const,weight_half]
  unfold levels
  linarith only [hb]

theorem observed_mass : s-floorS d = 2*(∫ x in Ico z 1, (1-x)*(g x+r)) := by
  rw [(h.tail_mass hs h.level).2,h.crossing,h.observation]

omit h in
theorem frozen_eq {a : ℝ → ℝ} (ha : a s = r) :
    EqOn (frozenInverse g a s) (shapePosition g r) levels := by
  intro y hy
  have hi := level_integral hs.smooth.continuousOn (levels_open hy)
  rw [frozenInverse,ha,shapePosition,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hy.1,intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm y]
  rfl

theorem frozen_mass {a : ℝ → ℝ} (ha : a s = r) :
    IntegrableOn (frozenInverse g a s) levels ∧ r = 2*∫ x in levels, frozenInverse g a s x := by
  have he := frozen_eq hs ha
  rw [setIntegral_congr_fun (show MeasurableSet levels from measurableSet_Ico) he]
  obtain ⟨hi,hr⟩ := h.position_mass hs
  exact ⟨hi.congr_fun he.symm measurableSet_Ico,hr⟩

end Reading
end PeriodicFronts

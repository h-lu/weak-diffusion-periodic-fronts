module
public import Solutions.LevelSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise existence, uniqueness and bounds for the invariant probability density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace LevelTransition

/-- Invariance at every possible observation level, including zero. -/
structure Invariant (Q : ℝ → ℝ → ℝ) (v : ℝ → ℝ) : Prop where
  prob : Density v 1
  fixed : ∀ x ∈ levels, transport Q v x = v x

variable {Q P : ℝ → ℝ → ℝ} {C r : ℝ} {u v : ℝ → ℝ}

theorem transport_remainder (h : Rows Q 1 C) (hv : Density v 1)
    (r : ℝ) (hx : x ∈ levels) :
    transport (remainder Q r) v x = transport Q v x - common r x := by
  unfold transport remainder
  simp_rw [mul_sub]
  rw [integral_sub (h.at_level hv.1 hx) (hv.1.mul_const _),
    integral_mul_const,hv.2.2,one_mul]

theorem invariant_density (h : Rows Q 1 C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hl : ∀ y ∈ levels, ∀ x ∈ levels, common r x ≤ Q y x) :
    Invariant Q (series (remainder Q r) r) := by
  have hp := h.subtract hr.1.le hl
  have hv := hp.series_density hr
  refine ⟨hv,fun x hx => ?_⟩
  have he := hp.series_recurrence hr hx
  rw [transport_remainder h hv r hx] at he
  linarith only [he]

theorem Invariant.comparable (hv : Invariant Q v) (h : Rows Q 1 C)
    (hl : ∀ y ∈ levels, ∀ x ∈ levels, common r x ≤ Q y x)
    (hx : x ∈ levels) : v x ∈ Icc (common r x) (C*(1-x)) := by
  rw [← hv.fixed x hx]
  refine ⟨?_,(h.majorant hv.prob hx).trans_eq (one_mul _)⟩
  calc
    common r x = ∫ y in levels, v y * common r x := by
      rw [integral_mul_const,hv.prob.2.2,one_mul]
    _ ≤ transport Q v x := setIntegral_mono_on (hv.prob.1.mul_const _)
      (h.at_level hv.prob.1 hx) measurableSet_Ico
      (fun y hy => mul_le_mul_of_nonneg_left (hl y hy x hx) (hv.prob.2.1 y hy))

theorem Invariant.ratio (hv : Invariant Q v) (h : Rows Q 1 C) {b : ℝ}
    (hq : ∀ z ∈ levels, Q z y ≤ b*Q z x)
    (hy : y ∈ levels) (hx : x ∈ levels) : v y ≤ b * v x := by
  rw [← hv.fixed y hy,← hv.fixed x hx,transport,transport,← integral_const_mul]
  apply setIntegral_mono_on (h.at_level hv.prob.1 hy)
    ((h.at_level hv.prob.1 hx).const_mul _) measurableSet_Ico
  intro z hz
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (hq z hz) (hv.prob.2.1 z hz)

/-- Pointwise signed transport bound. The common term disappears since
the two input densities have the same total mass. -/
theorem difference (h : Rows Q 1 C) (hp : Rows (remainder Q r) (1-r) C)
    (hu : Invariant Q u) (hv : Invariant Q v) (hx : x ∈ levels) :
    |u x - v x| ≤ transport (remainder Q r) (fun y => |u y - v y|) x := by
  let P := remainder Q r
  have he : u x - v x = ∫ y in levels, (u y*P y x-v y*P y x) := by
    rw [integral_sub (hp.at_level hu.prob.1 hx) (hp.at_level hv.prob.1 hx)]
    change u x - v x = transport P u x - transport P v x
    unfold P
    rw [transport_remainder h hu.prob r hx,transport_remainder h hv.prob r hx,
      hu.fixed x hx,hv.fixed x hx]
    ring
  rw [he]
  refine abs_integral_le_integral_abs.trans_eq (setIntegral_congr_fun measurableSet_Ico ?_)
  intro y hy
  dsimp only [P]
  rw [← sub_mul,abs_mul,abs_of_nonneg (hp.nonneg y hy x hx)]

theorem Invariant.unique (hu : Invariant Q u) (hv : Invariant Q v)
    (h : Rows Q 1 C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hl : ∀ y ∈ levels, ∀ x ∈ levels, common r x ≤ Q y x) :
    EqOn u v levels := by
  let w : ℝ → ℝ := fun y => |u y - v y|
  let m := ∫ y in levels, w y
  have hw : Density w m := ⟨(hu.prob.1.sub hv.prob.1).abs,fun _ _ => abs_nonneg _,rfl⟩
  have hp := h.subtract hr.1.le hl
  have he : m ≤ m*(1-r) := by
    refine (setIntegral_mono_on hw.1 (hp.push hw).1 measurableSet_Ico
      (fun _ hx => difference h hp hu hv hx)).trans_eq (hp.push hw).2.2
  have hm : m = 0 := by
    have h₁ : 0 ≤ m := setIntegral_nonneg measurableSet_Ico hw.2.1
    exact le_antisymm (le_of_mul_le_mul_right (by linarith only [he]) hr.1) h₁
  intro x hx
  have hz := (difference h hp hu hv hx).trans (hp.majorant hw hx)
  rw [hm,zero_mul] at hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

theorem unique_density (h : Rows Q 1 C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hl : ∀ y ∈ levels, ∀ x ∈ levels, common r x ≤ Q y x) :
    ∃ u, Invariant Q u ∧ ∀ v, Invariant Q v → EqOn u v levels := by
  have hu := invariant_density h hr hl
  exact ⟨_,hu,fun _ hv => hu.unique hv h hr hl⟩

end LevelTransition
end PeriodicFronts

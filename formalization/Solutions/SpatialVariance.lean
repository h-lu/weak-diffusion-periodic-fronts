module
public import Solutions.PastDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted spatial variance and characterization of equality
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
variable {v u g r : ℝ → ℝ} {C : ℝ}

def mass (r : ℝ → ℝ) := ∫ x in levels, r x
def average (r u : ℝ → ℝ) := ∫ x in levels, r x * u x
def variance (r u : ℝ → ℝ) := average r (square u) - (average r u)^2 / mass r

theorem square_average (hi : IntegrableOn r levels)
    (hu : IntegrableOn (fun x => r x * u x) levels)
    (hs : IntegrableOn (fun x => r x * square u x) levels) (m : ℝ) :
    IntegrableOn (fun x => r x * (u x-m)^2) levels ∧
    (∫ x in levels, r x * (u x-m)^2) =
      average r (square u) - (2*m)*average r u + m^2 * mass r := by
  have he : (fun x => r x * (u x-m)^2) =
      fun x => (r x * square u x - (2*m)*(r x*u x)) + m^2*r x := by
    ext x
    unfold square
    ring
  rw [he]
  have h₁ := hu.const_mul (2*m)
  have h₂ := hi.const_mul (m^2)
  refine ⟨(hs.sub h₁).add h₂,?_⟩
  refine (integral_add (hs.sub h₁) h₂).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub hs h₁,integral_const_mul,integral_const_mul]
  rfl

namespace Law
variable (h : Law d f w v)
include h

theorem rho_int : IntegrableOn (ρ f w v) levels := by
  obtain ⟨M,_,hb⟩ := h.rho_bound
  refine (integrable_const (μ := volume.restrict (Ico (0:ℝ) 1)) M).mono'
    (h.rho_cont.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [LevelTransition.ae_level] with x hx
  rw [Real.norm_of_nonneg (h.positive hx).le]
  exact hb x hx

theorem mass_pos : 0 < mass (ρ f w v) :=
  level_pos h.rho_int (fun _ hx => h.positive hx)

theorem first_int (hs : Slice u g C) :
    IntegrableOn (fun x => ρ f w v x * u x) levels := by
  obtain ⟨M,hM,hb⟩ := h.rho_bound
  refine integrable_by_square (C := M*(11*C)) (h.rho_cont.mul hs.regular.cont) ?_
  intro x hx
  rw [abs_mul,abs_of_pos (h.positive hx),mul_assoc]
  exact mul_le_mul (hb x hx)
    ((hs.height hx).trans (mul_le_mul_of_nonneg_left (size_le_square hx)
      (mul_nonneg (by norm_num) hs.pos.le))) (abs_nonneg _) hM.le

theorem second_int (hs : Slice u g C) :
    IntegrableOn (fun x => ρ f w v x * square u x) levels := by
  obtain ⟨M,hM,hb⟩ := h.rho_bound
  refine (hs.square_integrable.const_mul M).mono'
    ((h.rho_cont.mul hs.regular.square.cont).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [LevelTransition.ae_level] with x hx
  have hp : 0 ≤ square u x := sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (h.positive hx).le hp)]
  exact mul_le_mul_of_nonneg_right (hb x hx) hp

theorem centered (hs : Slice u g C) :
    ∃ m : ℝ, IntegrableOn (fun x => ρ f w v x * (u x-m)^2) levels ∧
      (∫ x in levels, ρ f w v x * (u x-m)^2) = variance (ρ f w v) u := by
  let m := average (ρ f w v) u / mass (ρ f w v)
  obtain ⟨hi,he⟩ := square_average h.rho_int (h.first_int hs) (h.second_int hs) m
  refine ⟨m,hi,he.trans ?_⟩
  have hp := h.mass_pos
  unfold variance m
  field_simp
  <;> ring

theorem variance_nonneg (hs : Slice u g C) : 0 ≤ variance (ρ f w v) u := by
  obtain ⟨m,_,he⟩ := h.centered hs
  rw [← he]
  exact setIntegral_nonneg measurableSet_Ico
    (fun _ hx => mul_nonneg (h.positive hx).le (sq_nonneg _))

theorem variance_zero (hs : Slice u g C) (h₀ : u 0 = 0) (he : variance (ρ f w v) u = 0)
    (hy : y ∈ levels) : u y = 0 := by
  obtain ⟨m,hi,hm⟩ := h.centered hs
  have hn : 0 ≤ᵐ[volume.restrict levels] fun x => ρ f w v x*(u x-m)^2 :=
    LevelTransition.ae_level.mono (fun _ hx => mul_nonneg (h.positive hx).le (sq_nonneg _))
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (hm.trans he)
  have hc : ContinuousOn (fun x => ρ f w v x*(u x-m)^2) levels :=
    h.rho_cont.mul ((hs.regular.cont.sub continuousOn_const).pow _)
  have hz := Measure.eqOn_Ico_of_ae_eq volume ha hc continuousOn_const
  have hu (x : ℝ) (hx : x ∈ levels) : u x = m := by
    have hq : ρ f w v x * (u x-m)^2 = 0 := hz hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left (h.positive hx).ne'))
  exact (hu y hy).trans ((hu 0 zero_level).symm.trans h₀)

end Law

end Reset

end PeriodicFronts

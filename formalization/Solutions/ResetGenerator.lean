module
public import Solutions.JumpIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact generator including both moving observation terms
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
variable {u v : ℝ → ℝ}

def factor (f : Shape) (w : ℝ → ℝ) (y : ℝ) := 2 * B y * f.second w y
def ρ (f : Shape) (w v : ℝ → ℝ) (y : ℝ) := v y / factor f w y
def sample (f : Shape) (w u : ℝ → ℝ) (y : ℝ) :=
  act f w y (fun t => u (Z f t))

theorem observed {d : ℝ} (hf : f.Valid d) (hu : Smooth u) :
    ContinuousOn (fun t => u (Z f t)) (Icc (0:ℝ) 1) :=
  hu.cont.comp (Z_cont hf) (fun _ ht => Z_mem hf ht)

namespace Law
variable (h : Law d f w v)
include h

theorem factor_pos (hy : y ∈ levels) : 0 < factor f w y :=
  mul_pos (mul_pos (by norm_num) (B_pos (levels_open hy))) (second_pos h.valid h.speed hy)

theorem positive (hy : y ∈ levels) : 0 < ρ f w v y := div_pos (h.pos hy) (h.factor_pos hy)

theorem rho_cont : ContinuousOn (ρ f w v) levels :=
  h.cont.div ((continuousOn_const.mul B_cont.continuousOn).mul (second_spatial h.valid h.speed))
    (fun _ hy => (h.factor_pos hy).ne')

theorem rho_bound : ∃ M : ℝ, 0 < M ∧ ∀ y ∈ levels, ρ f w v y ≤ M := by
  obtain ⟨k,_,hk,_,he⟩ := second_limits h.valid h.speed
  refine ⟨cap f/(2*k),div_pos h.cap_pos (by positivity),fun y hy => ?_⟩
  rw [ρ,div_le_div_iff₀ (h.factor_pos hy) (by positivity : 0 < 2*k)]
  have hp := B_pos (levels_open hy)
  have hb := (Green.B_lower hy).trans_eq rfl
  have hh := mul_le_mul hb (he y hy).1 hk.le hp.le
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right (h.bounds hy).2 hk.le,
    mul_le_mul_of_nonneg_left hh h.cap_pos.le]

theorem generator (hu : Smooth u) (hy : y ∈ levels) :
    linear f w u y = factor f w y * (sample f w u y - dual u y) := by
  let F := fun s => u (f.z s) - u y
  have ha : act f w y (fun t => F (level t)) = sample f w u y - u y := by
    change act f w y (fun t => u (Z f t)-u y) = _
    rw [act_sub h.valid h.speed hy (observed h.valid hu) continuousOn_const,
      act_const h.valid h.speed hy]
    rfl
  rw [act_band h.speed] at ha
  have ht := h.valid.travel_pos h.speed
  have hb := B_pos (levels_open hy)
  have hs := second_pos h.valid h.speed hy
  have hd := dual_identity u y
  have hu' : L₀ u y = 2*(B y*u y - B y*dual u y) := by linarith only [hd]
  rw [linear,hu',factor,show sample f w u y - dual u y =
    (sample f w u y - u y) + (u y - dual u y) by ring,← ha]
  unfold normal F
  field_simp
  <;> ring

theorem scaled (hu : Smooth u) (hy : y ∈ levels) :
    ρ f w v y * linear f w u y = v y*(sample f w u y - dual u y) := by
  rw [ρ,h.generator hu hy,← mul_assoc,div_mul_cancel₀ _ (h.factor_pos hy).ne']

theorem sample_Q (hu : Domain u) (hy : y ∈ levels) :
    (∫ x in levels, Q f w y x * dual u x) = sample f w u y := by
  refine (exchange h.valid h.speed hy hu.regular.dual_cont hu.moment).trans ?_
  exact act_congr (fun _ ht => hu.represents (Z_mem h.valid ht)) f w y

end Law

end Reset

end PeriodicFronts

module
public import Solutions.TrialRestBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One local majorant for every transported pressure graph
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (Γ : Frame d a b C w G)
include Γ

theorem restSpeed_bound (t : ℝ) {P : ℝ → ℝ} (hP : PressureGraph a b C P) (hy : y ∈ levels)
    (hH : 0 < H) (hR : ∀ x ∈ Icc (0:ℝ) 1, |response (path G t) w (P y) x| ≤ H) :
    |restSpeed d (path G t) w P y| ≤
      (H + kernelBound d (path G t) w a b * H + (C+b)/floorWidth d a)*C := by
  have he := restRate_bound Γ t (hP.range _ hy) hy hH hR
  have hk := kernelBound_pos Γ.near (Γ.valid t) Γ.speed hP.lower hP.upper
  have hd := div_pos (add_pos hP.pos hP.upper) (floor_pos Γ.near hP.lower)
  rw [restSpeed,abs_mul]
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm (1-y)]
  exact mul_le_mul_of_nonneg_left (hP.bound _ hy) (add_pos (add_pos hH (mul_pos hk hH)) hd).le

variable (h : SampleLimit A W k M G)
include h

theorem compact_response {I : Set ℝ} (hi : IsCompact I) :
    ∃ H : ℝ, 0 < H ∧ ∀ t ∈ I, ∀ p ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1,
      |response (path G t) w p x| ≤ H := by
  let K := I ×ˢ (Icc a b ×ˢ Icc (0:ℝ) 1)
  have hc := path_response h Γ.speed (S := K) continuous_fst.continuousOn
    continuous_snd.fst.continuousOn continuous_snd.snd.continuousOn
    (fun _ he => (Γ.graph 0).lower.trans_le he.2.1.1) (fun _ he => he.2.2)
  obtain ⟨U,hU⟩ := (hi.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hc
  refine ⟨max 1 U,zero_lt_one.trans_le (le_max_left _ _),fun t ht p hp x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hU (t,p,x) ⟨ht,hp,hx⟩).trans (le_max_right _ _)

theorem compact_majorant {I : Set ℝ} (hi : IsCompact I) :
    ∃ U : ℝ, ∀ t ∈ I, ∀ P, PressureGraph a b C P → ∀ y ∈ levels,
      |restSpeed d (path G t) w P y| ≤ U := by
  obtain ⟨H,hH,hR⟩ := compact_response Γ h hi
  obtain ⟨V,hV⟩ := hi.exists_bound_of_continuousOn (kernel_cont Γ h).continuousOn
  refine ⟨(H + V*H + (C+b)/floorWidth d a)*C,fun t ht P hP y hy => ?_⟩
  have he := restSpeed_bound Γ t hP hy hH (hR t ht _ (hP.range _ hy))
  have hv := hV t ht
  rw [Real.norm_eq_abs] at hv
  exact he.trans (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hv) hH.le)) le_rfl) hP.pos.le)

end TrialFlow

end PeriodicFronts

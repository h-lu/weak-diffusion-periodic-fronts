module
public import Solutions.GeometricUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dual lower bounds at a normalized deficit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace GeometricLoss
open TrialFlow Stationary EndGap JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open LongRange PowerHardy

def Test (l τ H s : ℝ) := ∃ m a b k, Fits l τ m a b k ∧ H*s^2 ≤ k*s-m^2

theorem Test.grow (h : Test l τ H s) (hl : l ≤ r) (hh : C ≤ H) : Test r τ C s := by
  obtain ⟨m,a,b,k,hf,he⟩ := h
  exact ⟨m,a,b,k,enlarge hf hl le_rfl hf.rate.2 hf.steep,
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans he⟩

theorem test_interval (hf : Fits l τ m a b k) (hH : 0 ≤ H) (hs : s ∈ Icc u v)
    (hu : H*u^2 ≤ k*u-m^2) (hv : H*v^2 ≤ k*v-m^2) : Test l τ H s := by
  refine ⟨m,a,b,k,hf,?_⟩
  rcases hs.1.eq_or_lt with he|he
  · exact he ▸ hu
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (he.trans_le hs.2))
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hv (sub_pos.mpr he).le,
    mul_nonneg (mul_nonneg hH (sub_pos.mpr he).le)
      (mul_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr (he.trans_le hs.2)).le)]

variable {e : ℝ}

def fraction (z e p t : ℝ) := ((1+z)*e*t)/(2*(1-z)*(p-e))

theorem fraction_eq (hz : z ∈ levels) (hp : e < p) :
    (1+z)*e*t = 2*(1-z)*(p-e)*fraction z e p t := by
  have hr := sub_pos.mpr hz.2
  have he := sub_pos.mpr hp
  exact (mul_div_cancel₀ _ (by positivity : 2*(1-z)*(p-e) ≠ 0)).symm

def normalized (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  fraction (f.z sLow) (1/Ceiling.scaled d) (TrialFlow.project d f w) (lossAt d f w)

theorem normalized_mem (h : Recur.Peak d w G)
    (hp : center d (G 0) w < TrialFlow.project d (G 0) w) :
    normalized d (G 0) w ∈ Ioc (0:ℝ) 1 := by
  have hz := (h.occurs.1 0).level low_band
  have hh := add_pos_of_pos_of_nonneg one_pos hz.1
  have he := one_div_pos.mpr (Ceiling.scaled_pos h.near.low)
  have ht := loss_pos h.near (h.occurs.1 0) h.speed hp
  have hr := sub_pos.mpr hz.2
  have hq := sub_pos.mpr (floor_project h)
  refine ⟨div_pos (mul_pos (mul_pos hh he) ht) (mul_pos (mul_pos two_pos hr) hq),?_⟩
  rw [normalized,fraction,div_le_iff₀ (by positivity),one_mul]
  exact loss_unit h

end GeometricLoss

end PeriodicFronts

module
public import Solutions.LateEnrich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two signs share one enlarged set of observation tests
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Green Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

theorem Joint.both (h : Joint z U x H T) (hU : Law z U T) (hH : 0 < H)
    (ha : a ∈ enriched z U x H 1) (hb : b ∈ enriched z U x H (-1)) :
    a^2+b^2 ≤ T^2 := by
  rcases ha with ha|⟨ha,h₁⟩ <;> rcases hb with hb|⟨hb,h₂⟩
  · exact hU.cost_of_samples ha hb
  · rw [add_comm]
    exact h.samples_bound hU hH hb h₂ (by norm_num) (by rw [neg_neg]; exact ha)
  · exact h.samples_bound hU hH ha h₁ (by norm_num) hb
  have hu : (a+b)*H ≤ 0 := by linarith only [h₁,h₂]
  have hv := nonpos_of_mul_nonpos_left hu hH
  rw [show a = 0 by linarith only [ha,hb,hv],show b = 0 by linarith only [ha,hb,hv]]
  simpa using sq_nonneg T

theorem enriched_control (hH : 0 < H)
    (he : BddAbove (enriched z U x H r)) (hu : 0 ≤ sSup (enriched z U x H r)) :
    let a := sSup (enriched z U x H r)
    controls z (fun y => r*U y) a ∧ r*x ≤ a*H := by
  constructor
  · intro y hy C hC hd
    rcases le_or_gt (r*U y) 0 with hh|hh
    · exact hh.trans (mul_nonneg hu hC.le)
    apply (div_le_iff₀ hC).mp
    exact le_csSup he (Or.inl (Or.inr ⟨y,C,hy,hC,hd,div_nonneg hh.le hC.le,
      (div_mul_cancel₀ _ hC.ne').le⟩))
  rcases le_or_gt (r*x) 0 with hh|hh
  · exact hh.trans (mul_nonneg hu hH.le)
  exact (div_le_iff₀ hH).mp (le_csSup he (Or.inr ⟨div_nonneg hh.le hH.le,
    (div_mul_cancel₀ _ hH.ne').le⟩))

theorem Joint.split (h : Joint z U x H T) (hU : Law z U T) (hH : 0 < H) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ T^2 ∧
      controls z U a ∧ controls z (fun y => -U y) b ∧ x ≤ a*H ∧ -x ≤ b*H := by
  have h₁ : 0 ∈ enriched z U x H 1 := Or.inl (zero_sample _ _ _)
  have h₂ : 0 ∈ enriched z U x H (-1) := Or.inl (zero_sample _ _ _)
  obtain ⟨hA,hB,ha,hb,hu⟩ := two_sups h₁ h₂ (fun _ hi _ hj => h.both hU hH hi hj)
  have hp := enriched_control hH hA ha
  have hq := enriched_control hH hB hb
  simp only [one_mul,neg_one_mul] at hp hq
  exact ⟨_,_,ha,hb,hu,hp.1,hq.1,hp.2,hq.2⟩

end LateTrace

end PeriodicFronts

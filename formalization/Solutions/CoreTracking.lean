module
public import Solutions.LiftPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The true time-dependent distance after restoring the signed exterior component
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {Φ : ℝ → X d} {ν decayRate L C : ℝ} {v : ℝ → Variation} {ζ : Variation}

/-- A single enlargement for both physical estimates. -/
def trackFactor (C decayRate L : ℝ) (ζ : Variation) : ℝ :=
  C*exp (decayRate*L) + (1+‖ζ‖)*C

theorem le_trackFactor (hc : 0 < C) (decayRate L : ℝ) (ζ : Variation) :
    C ≤ trackFactor C decayRate L ζ := by
  unfold trackFactor
  linarith only [mul_pos hc (exp_pos (decayRate*L)),mul_nonneg (norm_nonneg ζ) hc.le]

theorem Plan.CoreEstimate.tracking (h : CoreEstimate Y Φ q v ζ C ν decayRate L)
    (hc : 0 < C) (hν : 0 < ν) (hr : 0 < decayRate) (hL : 0 < L) :
    ∃ θ : ℕ → ℝ,
      (∀ j : ℕ, |θ (j+1)-θ j-L| ≤ C*envelope ν decayRate (j*L) (Y 0) q) ∧
      ∀ t : ℝ, 0 ≤ t →
        dist (Y t) (Φ (t+phaseShift θ L t)) ≤
          trackFactor C decayRate L ζ * envelope ν decayRate t (Y 0) q := by
  obtain ⟨hv,θ,hθ⟩ := h
  refine ⟨θ,fun j => (hθ j).1,fun t ht => ?_⟩
  let j := phaseIndex L t
  let s := (j:ℝ)*L
  let a := t-s
  have ha : a ∈ Icc (0:ℝ) L := phaseIndex_mem hL ht
  have he : s+a = t := by unfold a; ring
  have hφ : t + phaseShift θ L t = θ j + a := by
    change t + (θ j - s) = θ j + (t-s)
    ring
  have hi : Tangent d ν (compensated Y v ζ (s+a) - coords (Φ (θ j+a))) ∧
      vSize d ν (compensated Y v ζ (s+a) - coords (Φ (θ j+a))) ≤
        C*envelope ν decayRate s (Y 0) q := (hθ j).2 a ha
  have hu := envelope_segment hr ha.1 ha.2 ν s (Y 0) q
  rw [he] at hi hu
  rw [hφ]
  refine (restore_norm _ _ (v t) ζ).trans ?_
  have hk := (hi.1.norm_le hν.le).trans
    (hi.2.trans (mul_le_mul_of_nonneg_left hu hc.le))
  have hl := mul_le_mul_of_nonneg_left (hv t ht) (show 0 ≤ 1+‖ζ‖ by positivity)
  rw [trackFactor,add_mul (C * _),mul_assoc C,mul_assoc (1+‖ζ‖) C]
  exact add_le_add hk hl

theorem Plan.CoreEstimate.local_estimate (h : CoreEstimate Y Φ q v ζ C ν decayRate L)
    (hp : RegularPeriodic ε η Φ)
    (hc : 0 < C) (hν : 0 < ν) (hr : 0 < decayRate) (hL : 0 < L) :
    (∀ t : ℝ, 0 ≤ t → distZero (Y t) Φ ≤ trackFactor C decayRate L ζ * envelope ν decayRate t (Y 0) q) ∧
    (weighted (moment d 1) (Y 0) q < ⊤ → ∃ u : ℝ, PhaseLimit Y Φ u) := by
  obtain ⟨θ,hθ,he⟩ := h.tracking hc hν hr hL
  refine ⟨fun t ht => (distZero_le _ _ _).trans (he t ht),fun hw => ?_⟩
  obtain ⟨u,hu⟩ := phaseShift_limit hL hν hr hw hθ
  have h₁ := (envelope_tendsto hν hr (Y 0) q).const_mul (trackFactor C decayRate L ζ)
  rw [mul_zero] at h₁
  have h₂ := h₁.add (phaseShift_converge hp hu)
  rw [add_zero] at h₂
  refine ⟨u,squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₂⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (dist_triangle (Y t) (Φ (t+phaseShift θ L t)) (Φ (t+u))).trans
    (add_le_add (he t ht) le_rfl)

end PeriodicFronts

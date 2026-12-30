module
public import Solutions.JointMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized time derivative at a pressure maximum
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C e w T : ℝ}

def pressureSpeed (ε e : ℝ) (p : X d) (y : ℝ) :=
  (stateP p y)^2 / B y * (e*deriv (deriv (stateP p)) y+2*e*scaledDrift ε p)

theorem FullProfile.penalized_time (h : FullProfile ε Y n) (hε : 0 < ε)
    (e w t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun r => penalized e w (Y r) y)
      (ε*pressureSpeed ε e (Y t) y) t := by
  refine ((((h.stateP_time hε t hy).div_const (B y)).const_mul e).sub_const
    (w/arcWeight y)).congr_deriv ?_
  unfold pressureSpeed
  ring

theorem upper_speed (hd : ContDiffAt ℝ ∞ (stateP p) y) (hy : y ∈ openLevels)
    (hm : ∀ z ∈ openLevels, penalized e w p z ≤ penalized e w p y) :
    pressureSpeed ε e p y ≤
      (pressureRatio p y)^2 * (2*(arcWeight y)^2*(e*scaledDrift ε p-penalized e w p y)
        - w/arcWeight y) := by
  have hb := B_pos hy
  have hw := arcWeight_pos hy
  have hl := penalized_contact hd hy hm
  have hu := mul_le_mul_of_nonneg_left (add_le_add_left hl (2*e*scaledDrift ε p))
    (show 0 ≤ (stateP p y)^2 / B y by positivity)
  refine le_trans (show pressureSpeed ε e p y ≤ _ from hu) ?_
  apply le_of_eq
  unfold pressureRatio
  rw [← arcWeight_sq hy]
  field_simp
  ring

theorem MiddleBox.ratio (h : MiddleBox ε η K a b C) (hp : p ∈ K) (hy : y ∈ openLevels) :
    pressureRatio p y ∈ Icc (1/C) C := by
  obtain ⟨hl,hu⟩ := h.pressure _ hp _ hy
  refine ⟨(le_div_iff₀ (B_pos hy)).mpr ?_,(div_le_iff₀ (B_pos hy)).mpr hu⟩
  rwa [div_mul_eq_mul_div,one_mul]

theorem MiddleBox.speed_bound (h : MiddleBox ε η K a b C) (hp : p ∈ K)
    (hd : ContDiffAt ℝ ∞ (stateP p) y) (hy : y ∈ openLevels)
    (he : |e| = 1) (hw : FutureWindow ε η C (b-a) w T)
    (hm : ∀ z ∈ openLevels, penalized e w p z ≤ penalized e w p y) :
    pressureSpeed ε e p y ≤ 8*C^3*w := by
  have hc := h.pos
  have hu := hw.tol.1
  have hk := h.future_control hp he hw (penalized_bound hu hm)
  have h₁ := arcWeight_pos hy
  have hb := h.ratio hp hy
  have ha := pow_le_pow_left₀ (lt_of_lt_of_le (one_div_pos.mpr hc) hb.1).le hb.2 2
  have hz : 2*(arcWeight y)^2*(e*scaledDrift ε p-penalized e w p y) - w/arcWeight y ≤
      8*C*w := by
    have hl := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hk) (sq_nonneg (arcWeight y))
    have hh := mul_le_mul_of_nonneg_right (B_le_one y) (mul_pos hc hu).le
    rw [arcWeight_sq hy] at hl ⊢
    linarith only [hl,hh,div_pos hu h₁]
  exact (upper_speed hd hy hm).trans (by
    linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (pressureRatio p y)),
      mul_le_mul_of_nonneg_right ha (mul_pos hc hu).le])


def price (C : ℝ) := (8*C^5)^3

theorem price_pos (h : 0 < C) : 0 < price C := by unfold price; positivity

theorem price_bound {u r z : ℝ} (hc : 0 < C) (hw : 0 < w) (hu : 0 < u)
    (hr : 1/C ≤ r) (hs : -8*C^3*w ≤ r^2*(2*u^2*(-z)-w/u)) :
    z ≤ price C*w := by
  rcases le_or_gt z 0 with hz|hz
  · exact hz.trans (mul_pos (price_pos hc) hw).le
  let A := 8*C^5
  have ha : 0 < A := by unfold A; positivity
  have h₁ := pow_le_pow_left₀ (one_div_pos.mpr hc).le hr 2
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 2*u^2*z+w/u by positivity)
  have h₃ : 2*u^2*z + w/u ≤ A*w := by
    have hl : (1/C)^2*(2*u^2*z+w/u) ≤ 8*C^3*w := by linarith only [h₂,hs]
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (sq_pos_of_pos hc)] at hl
    unfold A
    linarith only [hl]
  have h₄ : 1 ≤ A*u := by
    have hu' : w/u ≤ A*w := (le_add_of_nonneg_left (by positivity)).trans h₃
    apply le_of_mul_le_mul_right _ hw
    linarith only [(div_le_iff₀ hu).mp hu']
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ h₄ (n := 2)) hz.le
  change z ≤ A^3*w
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ (sq_nonneg A),
    show 0 < A^2*(w/u) by positivity, hz]

theorem MiddleBox.at_peak (h : MiddleBox ε η K a b C) (hp : p ∈ K)
    (hd : ContDiffAt ℝ ∞ (stateP p) y) (hy : y ∈ openLevels) (hw : 0 < w)
    (hm : ∀ z ∈ openLevels, penalized e w p z ≤ penalized e w p y)
    (hs : -8*C^3*w ≤ pressureSpeed ε e p y) :
    penalized e w p y - e*scaledDrift ε p ≤ price C*w := by
  apply price_bound h.pos hw (arcWeight_pos hy) (h.ratio hp hy).1
  rw [neg_sub]
  exact hs.trans (upper_speed hd hy hm)

end PeriodicFronts


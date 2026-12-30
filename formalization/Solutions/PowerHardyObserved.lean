module
public import Solutions.PowerHardyRestricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A scalar energy obstruction for the observed upper projection
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem lower_loss (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (h : center d f w < project d f w)
    (hs : 0 < s) (hs' : s ≤ project d f w * Sweep.reach f)
    (hr : r ∈ Icc (0:ℝ) 1) (hr' : 1-f.z sLow ≤ r) (p : ℝ) :
    max (JointMass.cost d f w+gap d*(p-project d f w)) (p*gap d-MassDistance.outerHi s r) ≤
      UpperPrice.loss d f w p (project d f w) := by
  have hz := hf.level low_band
  have hu := MassDistance.outer_ceiling hf hw hs hs'
    ⟨(sub_pos.mpr hz.2).le,sub_le_self _ hz.1⟩ hr hr'
  unfold UpperPrice.loss
  exact max_le (by linarith only [JointMass.above hn hf hw h]) (sub_le_sub_left hu _)

theorem peak_test (h : Recur.Peak d w G)
    (hp : p ∈ Icc (project d (G 0) w) (press (G 0) w ((G 0).z sLow)))
    (ht : t ≤ UpperPrice.loss d (G 0) w p (project d (G 0) w))
    (hw : FitWidth d (G 0) (1/Ceiling.scaled d) p τ T u v)
    (hk : Fits (p/(1/Ceiling.scaled d)) τ m a b k) :
    let g := G 0
    let e := 1/Ceiling.scaled d
    k*((1+g.z sLow)*e*(p-e)) * (t/2) ≤
      (1-g.z sLow)*m^2*(p-e)^2 + T/(1+g.z sLow)*(TrialFlow.trial d g w).No^2 := by
  have hf := h.occurs.1 0
  have h₁ := one_div_pos.mpr (Ceiling.scaled_pos h.near.low)
  have h₂ := (floor_project h).trans_le hp.1
  have h₃ := sub_pos.mpr h₂
  have hz := hf.level low_band
  have hu := weaken h₁ h₂ hz.1 (peak_loss h hp) ht
  have hc := local_cover h.near hf h.speed h₂
    (fun _ hx => (Ceiling.scaled_pressure h.occurs h.near.low h.speed 0 hx).le) hw
  have hT : 0 < T := pos_of_mul_pos_right
    ((add_pos (mul_pos (h₁.trans h₂) h.near.1)
      (div_pos (sub_pos.mpr hz.2) two_pos)).trans_le hw.start) hw.denom.le
  have he := mul_le_mul_of_nonneg_right (hu _ _ _ _ _ _ hk hT.le hc) (sq_nonneg (p-1/Ceiling.scaled d))
  have hq := add_pos_of_pos_of_nonneg one_pos hz.1
  dsimp only
  rw [energy,add_mul,div_mul_eq_mul_div] at he
  field_simp at he ⊢
  linarith only [he]

end PowerHardy

end PeriodicFronts

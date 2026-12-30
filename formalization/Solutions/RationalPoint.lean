module
public import Solutions.RationalDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common rational decay rate for the entire response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w) (h : ObservationRate.Family d f w H 0 C)
include hf hw h

theorem response (hp : 0 < p) (hy : y ∈ levels) :
    let g := p*B y*reach f
    |(TrialFlow.trial d f w).response p y| ≤
      (14/25*H+C)*factor g g*(TrialFlow.trial d f w).Ni := by
  let v := velocity f w y p
  let g := p*B y*reach f
  have hx := levels_open hy
  have hg : 0 < g := mul_pos (mul_pos hp (B_pos hx)) (reach_pos hf)
  have hv : 0 < v := velocity_pos hf hw hx hp
  have hm := weight_pos hf hw hv
  have hs := at_pressure hf hw hx hp
  obtain ⟨a,b,ha,h₁,h₂⟩ := h.pair
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hi := Ni_nonneg d f w
  have he := double_abs hf hv hc h₁ h₂ h.positive hi ha hg.le
    (BackDecay.scale_lower hf hw hx hp) hs
  have hu : share f w v ≤ factor g g * weight f w v := by
    refine hs.trans ((gap_share hg.le).trans ?_)
    rw [mul_comm (factor g g)]
    exact mul_le_mul_of_nonneg_right (by linarith only [weight_lower hf hw hv]) (factor_pos hg.le hg.le).le
  have hb := mul_le_mul hu h.error (abs_nonneg _)
    (mul_nonneg (factor_pos hg.le hg.le).le hm.le)
  apply le_of_mul_le_mul_right _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm]
  have hj := response_decompose (d := d) hf hc hp hy
  dsimp only at hj ⊢
  rw [hj]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (share_bounds hf hw hv).1]
  exact (add_le_add he hb).trans_eq (by dsimp only [g,v]; ring)

end RationalResponse

end PeriodicFronts

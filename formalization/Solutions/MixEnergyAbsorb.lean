module
public import Solutions.MixEnergyDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absorption of all lower order terms except the potential and forcing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Scales
variable (D : Scales k K)

theorem remaining_bound {H F Q : ℝ} (hm : M^2 = D.L*H^2 + D.N*F^2 + Q^2) :
    (4*D.L*K+(D.L*K)^2)*H^2 + M^2 - k*D.L*F^2 +
    ((5*D.N*K)^2*F^2 + M^2 - k*D.N*Q^2) + (7*K+4*K^2/k)*M^2 ≤
      D.penalty*H^2 - (10*K+3)*M^2 := by
  have hu := mul_le_mul_of_nonneg_right D.absorb_F (sq_nonneg F)
  have hv := mul_le_mul_of_nonneg_right D.absorb_Q (sq_nonneg Q)
  have hh := congrArg (fun w => loss k K*w) hm
  unfold penalty
  unfold loss at hu hv hh ⊢
  linarith only [hu,hv,hh]

theorem remainder_le (hf : Coeff k K f) (hx : x ∈ openLevels)
    (hc : |c| ≤ K*D.amp g x) :
    D.remainder f g c x ≤ D.penalty*shapePotential g x^2 - (10*K+3)*D.E g x := by
  have ha : f x ∈ Icc k K := ⟨hf.lower x hx,hf.upper x hx⟩
  have hh := D.h_le (H := shapePotential g x) (F := anchored g x) hx ha hc
  have hu := D.f_le (F := anchored g x) hx ha.1 hc (hf.drift_le D.pos hx) (D.abs_Q g x)
  have hv := q_le (Z := dx (density g) x) D.pos hx ha.1 hc (hf.transport_le D.pos hx)
    (hf.reaction_le D.pos hx) (D.abs_Q g x)
  have hw : D.amp g x^2 = D.L*shapePotential g x^2 + D.N*anchored g x^2 + density g x^2 :=
    D.amp_sq g x
  rw [← D.amp_sq]
  exact (add_le_add (add_le_add hh hu) hv).trans (D.remaining_bound hw)

theorem velocity_le (F : Flow α k K l r) (ht : t ∈ F.regular) (hx : x ∈ levels)
    (hc : |F.V t 0| ≤ K*D.amp (F.g t) x)
    (hs : dxx (D.E (F.g t)) x ≤ 20*D.E (F.g t) x) :
    D.velocity F t x ≤ D.penalty*shapePotential (F.g t) x^2 - 3*D.E (F.g t) x +
      D.amp (F.g t) x*D.linearSize (F.j t) x := by
  have hf := F.coeff ht
  have hi := levels_open hx
  have ha := D.pos.le.trans (hf.lower x hi)
  have hu := mul_le_mul_of_nonneg_left hs ha
  have hv := mul_le_mul_of_nonneg_right (hf.upper x hi) (D.E_nonneg (F.g t) x)
  rw [velocity]
  refine add_le_add ?_ (D.pairing_le _ _ _)
  linarith only [hu,hv,D.remainder_le hf hi hc]

end Scales

end Mix

end PeriodicFronts

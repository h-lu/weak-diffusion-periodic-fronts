module
public import Solutions.ModeDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided pressure bounds from the passage frame and earlier transversality
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


open Passage

theorem view_pressure (hv : View d k K (centered Q t) s (shift Q t) z)
    (hx : x ∈ openLevels) :
    inverseSlope Q t x ∈ Icc (B x/K) (B x/k) := by
  have hu := Twin.Coupling.slope_mem hv hx
  have hb := B_pos hx
  have hk := hv.data.pos
  have hK := hv.data.M_pos
  have hp := pos_of_mul_pos_right (hk.trans_le hu.1) hb.le
  rw [inverseSlope]
  exact ⟨(div_le_div_iff₀ hK hp).mpr (by rw [one_mul]; exact hu.2),
    (div_le_div_iff₀ hp hk).mpr (by rw [one_mul]; exact hu.1)⟩

theorem B_sqrt (hx : x ∈ openLevels) : B x ≤ √(B x) := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (B_pos hx).le,sq]
  exact mul_le_of_le_one_left (B_pos hx).le (B_le_one x)

theorem frame_localized {D : Leg d} (hF : Frame k K ε η D) (hk : 0 < k) (hε : 0 < ε) :
    (tangent ε (electric D.Y) D.Q).Localized := by
  refine ⟨14+2*ε/k,by positivity,fun t x hx => ?_⟩
  have h := view_pressure (hF.read t) hx
  have hb := B_pos hx
  have hK := (hF.read t).data.M_pos
  have hp := (div_pos hb hK).trans_le h.1
  have he : |F (electric D.Y t)| ≤ 14 := by
    rw [F,abs_mul,abs_of_pos (show (0:ℝ)<7 by norm_num)]
    linarith only [hF.electric_bound t]
  change |B x * F (electric D.Y t) + 2*ε*inverseSlope D.Q t x| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hb,abs_of_pos hp,abs_of_pos (mul_pos two_pos hε)]
  refine (add_le_add (mul_le_mul_of_nonneg_left he hb.le)
    (mul_le_mul_of_nonneg_left h.2 (mul_pos two_pos hε).le)).trans ?_
  rw [show B x*14+2*ε*(B x/k)=(14+2*ε/k)*B x by ring]
  exact mul_le_mul_of_nonneg_left (B_sqrt hx) (by positivity)

theorem Variation.localized (h : Variation ε η T s Φ n P) (hp : FirstReturn W ε η Φ T)
    (h₀ : Twin.Prepared d W W k K ε η) :
    (tangent ε (electric Φ) (quantile d n)).Localized :=
  frame_localized (h₀.left.1 ⟨Φ,quantile d n,crossLevel d n,0,T⟩ hp.2.1
    (h.profile.inverseFlow hp.1.1.1 h₀.left.2.1 h₀.left.2.2.2.2.1)) h₀.pos h₀.left.2.1

theorem Variation.earlier (h : Variation ε η T s Φ n P) (hp : FirstReturn W ε η Φ T)
    (h₀ : Twin.Prepared d W W k K ε η) (l : ℝ) :
    P.Free l (tangent ε (electric Φ) (quantile d n)) := by
  have he := h₀.left.2.1
  have hη := h₀.left.2.2.2.2.1
  exact h.free.earlier h.bounded (h.localized hp h₀) hp.2.2.1.1 h.law
    (tangent_equation h.profile hp.1.1 he hη s) he hη
    (fun t => levels_open (h.profile.cross_mem t)) l


end PastFlow

end Attract

end PeriodicFronts

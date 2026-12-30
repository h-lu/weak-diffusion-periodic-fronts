module
public import Solutions.GaugeForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A decreasing barrier on a finite past interval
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

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

namespace Barrier
variable {α β p₀ : ℝ}


def heightAt (ε K δ r t : ℝ) := δ+ε*damping K*δ*(r-t)
def leftEnd (ε K δ r : ℝ) := r-2/(ε*damping K*δ)
def bound (ε K δ r C : ℝ) (t x : ℝ) :=
  heightAt ε K δ r t * cap (1/2) x + C * cap weight x

theorem interval (he : 0 < ε) (hK : 0 < K) (hd : 0 < δ) (r : ℝ) :
    leftEnd ε K δ r ≤ r ∧ 2 ≤ heightAt ε K δ r (leftEnd ε K δ r) := by
  have hh := damping_pos hK
  have hp : 0 < ε*damping K*δ := by positivity
  rw [leftEnd,heightAt,sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
  exact ⟨sub_le_self _ (by positivity),le_add_of_nonneg_left hd.le⟩

theorem height_ge (he : 0 < ε) (hK : 0 < K) (hd : 0 < δ) (ht : t ≤ r) :
    δ ≤ heightAt ε K δ r t :=
  le_add_of_nonneg_right (mul_nonneg (mul_pos (mul_pos he (damping_pos hK)) hd).le
    (sub_nonneg.mpr ht))

theorem nonneg (he : 0 < ε) (hK : 0 < K) (hd : 0 < δ) (hC : 0 ≤ C) (ht : t ≤ r)
    (hx : x ∈ openLevels) : 0 ≤ bound ε K δ r C t x :=
  add_nonneg (mul_nonneg (hd.le.trans (height_ge he hK hd ht)) (positive _ hx).le)
    (mul_nonneg hC (positive _ hx).le)

theorem start (he : 0 < ε) (hK : 0 < K) (hd : 0 < δ) (hC : 0 ≤ C) (r : ℝ)
    (hx : x ∈ openLevels) :
    2*√(B x) ≤ bound ε K δ r C (leftEnd ε K δ r) x := by
  rw [bound,half_eq]
  exact (mul_le_mul_of_nonneg_right (interval he hK hd r).2 (sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg hC (positive _ hx).le))

theorem finish (ε K δ r C x : ℝ) :
    bound ε K δ r C r x = C*cap weight x + δ*√(B x) := by
  rw [bound,heightAt,half_eq,sub_self,mul_zero,add_zero,add_comm]

theorem spatial (ε K δ r C t : ℝ) : Mix.Smooth (bound ε K δ r C t) :=
  (contDiffOn_const.mul (smooth _)).add (contDiffOn_const.mul (smooth _))

theorem continuous (ε K δ r C : ℝ) (S : Set ℝ) :
    ContinuousOn (Function.uncurry (bound ε K δ r C)) (S ×ˢ openLevels) := by
  have hs (α : ℝ) : ContinuousOn (fun z : ℝ × ℝ => cap α z.2) (S ×ˢ openLevels) :=
    (smooth α).continuousOn.comp continuous_snd.continuousOn fun _ hz => hz.2
  have hh : Continuous (heightAt ε K δ r) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id'))
  exact (((hh.comp continuous_fst).continuousOn).mul (hs _)).add (continuousOn_const.mul (hs _))

theorem derivative (ε K δ r C t x : ℝ) :
    HasDerivAt (fun u => bound ε K δ r C u x) (-(ε*damping K*δ)*cap (1/2) x) t := by
  refine ((((((hasDerivAt_id' t).const_sub r).const_mul (ε*damping K*δ)).const_add δ).mul_const
    (cap (1/2) x)).add_const (C*cap weight x)).congr_deriv ?_
  ring

theorem second (ε K δ r C t : ℝ) (hx : x ∈ openLevels) :
    deriv (deriv (bound ε K δ r C t)) x =
      heightAt ε K δ r t*deriv (deriv (cap (1/2))) x + C*deriv (deriv (cap weight)) x := by
  unfold bound
  rw [second_combine (f := fun y => heightAt ε K δ r t*cap (1/2) y)
    (contDiffOn_const.mul (smooth _)) (smooth _) _ hx,second_scale (smooth _) _ hx]


end Barrier

end Gauge

end PastFlow

end Attract

end PeriodicFronts

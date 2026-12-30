module
public import Solutions.ModeFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The diagonal comparison fixes the reference trajectory and its exact observation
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


def Diagonal (H : Twin.Coupling d) := H.Q = H.P ∧ H.f = id

theorem diagonal_series (hp : FirstReturn W ε η Φ T) (hn : FullProfile ε Φ n)
    (h₀ : Twin.Prepared d W W k K ε η) :
    ∃ H : Twin.Coupling d, H.Good W W k K ε η ∧ Diagonal H ∧
      H.P.Y = Φ ∧ H.P.Q = quantile d n ∧ H.P.z = crossLevel d n := by
  obtain ⟨u,v,hv⟩ := hp.2.1.2.2.1
  let S : Twin.Series d := ⟨Φ,quantile d n,crossLevel d n,weave u v⟩
  have ha : S.Legal W ε η := by
    refine ⟨hp.2.1,hn.inverseFlow hp.1.1.1 h₀.left.2.1 h₀.left.2.2.2.2.1,fun j => ?_⟩
    simp only [S,weave_left,weave_right]
    exact hv j
  choose a b c h using fun j => h₀.route _ (h₀.left.run (ha.on j))
  exact ⟨⟨S,S,id,a,b,c,a,b,c⟩,⟨h₀,ha,ha,fun j =>
    ⟨⟨continuousOn_id,strictMono_id.strictMonoOn _,rfl,rfl,rfl,fun _ _ => rfl,
      fun _ _ => rfl⟩,h j,h j⟩⟩,⟨rfl,rfl⟩,rfl,rfl,rfl⟩

theorem joint_speed_pos (h : D₀.Good W W k K ε η) (t : ℝ) :
    0 < |deriv (electric D₀.P.Y) t| + |deriv (sensor D₀.P.Y) t| := by
  obtain ⟨j,hj⟩ := h.fst.contains t
  have ha := (h.frame₁ j).landing (h.orient j) (h.pair j).fst
  rcases le_total t (D₀.a j) with ht|ht
  · have hd : 0 < side j*deriv (sensor D₀.P.Y) t := ha.2.2.2.1 t ⟨hj.1,ht⟩
    have hu := hd.trans_le (le_abs_self _)
    rw [abs_mul,(h.orient j).abs_eq,one_mul] at hu
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) hu
  have hd : 0 < -side j*deriv (electric D₀.P.Y) t := ha.2.2.2.2 t ⟨ht,hj.2.le⟩
  have hu := hd.trans_le (le_abs_self _)
  rw [abs_mul,(h.orient j).neg_abs,one_mul] at hu
  exact add_pos_of_pos_of_nonneg hu (abs_nonneg _)


end PastFlow

end Attract

end PeriodicFronts

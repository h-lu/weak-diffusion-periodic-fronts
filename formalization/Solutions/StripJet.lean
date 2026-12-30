module
public import Solutions.StripGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Product remainders for a scalar equation with arbitrary smooth spatial coefficients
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

open SpaceJet
namespace Interior
variable {ι : Type*} {A B₁ C₁ H₁ F₁ G₁ w₁ : ι → ℝ → ℝ} {D₁ : ℕ → ℝ}


def rate (A B₁ C₁ H₁ F₁ : ι → ℝ → ℝ) :=
  A * dx 2 F₁ + B₁ * dx 1 F₁ + C₁ * F₁ + H₁

theorem derivative_two (j : ℕ) (F₁ : ι → ℝ → ℝ) :
    dx j (dx 2 F₁) = dx (j+2) F₁ := by
  rw [dx_succ' 1,← dx_succ',← dx_succ']

theorem principal (ha : Through N A) (hf : Top N w₁ F₁) (hw : 1 ≤ w₁) :
    Growth w₁ (dx N (A*dx 2 F₁)-A*dx (N+2) F₁) := by
  cases N with
  | zero =>
    rw [dx_zero,sub_self]
    exact Growth.zero (zero_le_one.trans hw)
  | succ N =>
    have hh := (ha.top (le_refl 1)).remainder (le_refl 1) (hf.smooth.diff 2) hw
      (fun j hj => by
        rw [derivative_two]
        exact hf.bound_all hw (by omega))
    rwa [one_mul,derivative_two] at hh

theorem drift (hb : Through N B₁) (hf : Top N w₁ F₁) (hw : 1 ≤ w₁) :
    Growth w₁ (dx N (B₁*dx 1 F₁)) := by
  rw [leibniz hb.smooth (hf.smooth.diff 1)]
  apply Growth.sum _ _ (zero_le_one.trans hw)
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold term
  rw [← dx_succ']
  exact ((Growth.const _).left (hb.bound j h)).left (hf.bound_all hw (by omega))

def scale (N : ℕ) (F₁ : ι → ℝ → ℝ) := fun i x => 1+|dx (N+1) F₁ i x|

theorem error (ha : Through N A) (hb : Through N B₁) (hc : Through N C₁)
    (hh : Through N H₁) (hf : Through N F₁) :
    Growth (scale N F₁) (dx N (rate A B₁ C₁ H₁ F₁)-A*dx (N+2) F₁) := by
  have hw : 1 ≤ scale N F₁ := fun _ _ => le_add_of_nonneg_right (abs_nonneg _)
  have ht : Top N (scale N F₁) F₁ :=
    ⟨hf,1,one_pos,fun i x => by rw [one_mul]; exact le_add_of_nonneg_left one_pos.le⟩
  have he := (((principal ha ht hw).add (drift hb ht hw)).add
    (((hc.mul hf).bound N le_rfl).mono hw)).add ((hh.bound N le_rfl).mono hw)
  have hs := ha.smooth.mul (hf.smooth.diff 2)
  have hs' := hb.smooth.mul (hf.smooth.diff 1)
  have hs'' := hc.smooth.mul hf.smooth
  rw [rate,dx_add ((hs.add hs').add hs'') hh.smooth,dx_add (hs.add hs') hs'',dx_add hs hs']
  convert he using 1
  abel


end Interior

end PastFlow

end Attract

end PeriodicFronts

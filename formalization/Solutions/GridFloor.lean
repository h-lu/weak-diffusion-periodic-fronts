module
public import Solutions.GridGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Computing the mass parameter from the right endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ}

def extent (j : ℕ) := 1330*(point 99998-j)
def massArg (j : ℕ) := downDiv (extent j) (898*base+extent j)

theorem mass_argument (j : ℕ) :
    val (massArg j) ≤ val (extent j)/(898+val (extent j)) := by
  have he := lo_div (extent j) (898*base+extent j)
  rw [add,factor,one,mul_one,Nat.cast_ofNat] at he
  exact he

theorem argument_mem (j : ℕ) : val (massArg j) ∈ Ico (0:ℝ) 1 := by
  have hh := nn (extent j)
  exact ⟨nn _,(mass_argument j).trans_lt
    ((div_lt_one (by positivity)).mpr (by linarith))⟩

theorem argument_floor (j : ℕ) : Floor (val j) (val (massArg j)) := by
  have hh := nn (extent j)
  have he := (le_div_iff₀ (by positivity : 0 < 898+val (extent j))).mp (mass_argument j)
  rw [extent,factor,sub_eq,single] at he
  rcases le_total (val j) (↑(99998:ℕ)/100000:ℝ) with hu|hu
  · rw [max_eq_left (sub_nonneg.mpr hu)] at he
    norm_num only [Nat.cast_ofNat] at he
    exact Or.inr (by linarith only [he])
  rw [max_eq_right (sub_nonpos.mpr hu)] at he
  exact Or.inl (le_antisymm (by linarith only [he]) (nn _))

end Grid

end PeriodicFronts

module
public import Solutions.MixPairContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Strict time inequality for a positive spatial maximum of the two-point ratio
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Envelope
variable (R : Envelope α k K)

def ratio (ε : ℝ) (g : ℝ → ℝ) (z : ℝ × ℝ) :=
  (shapePotential g z.1 - shapePotential g z.2)/(R.P ε z.1 + R.P ε z.2)

theorem sum_pos (he : 0 ≤ ε) (hx : x ∈ levels) (hy : y ∈ levels) :
    0 < R.P ε x + R.P ε y :=
  add_pos (R.P_pos he (levels_open hx)) (R.P_pos he (levels_open hy))

theorem ratio_bound (he : 0 ≤ ε) (hg : Slice α g) {z : ℝ × ℝ} (hz : z ∈ levels ×ˢ levels) :
    R.ratio ε g z ≤ (8/R.δ)*levelSize α g := by
  have hh (x : ℝ) (hx : x ∈ levels) :
      |shapePotential g x| ≤ (8/R.δ)*levelSize α g*R.P ε x := by
    have hd := R.small
    refine (hg.potential_growth R.exponent (levels_open hx)).trans ?_
    have hu := mul_le_mul_of_nonneg_left (R.P_lower he (levels_open hx)) (size_nonneg hg.finite)
    field_simp
    linarith only [hu]
  apply (div_le_iff₀ (R.sum_pos he hz.1 hz.2)).mpr
  rw [mul_add]
  exact ((le_abs_self _).trans (abs_sub _ _)).trans (add_le_add (hh _ hz.1) (hh _ hz.2))

theorem ratio_deriv (F : Flow α k K l r) (ht : t ∈ F.regular)
    (he : 0 ≤ ε) {z : ℝ × ℝ} (hz : z ∈ levels ×ˢ levels)
    (hp : 0 < R.ratio ε (F.g t) z)
    (hm : ∀ w ∈ levels ×ˢ levels, R.ratio ε (F.g t) w ≤ R.ratio ε (F.g t) z) :
    ∃ v, HasDerivAt (fun u => R.ratio ε (F.g u) z) v t ∧
      R.γ*R.ratio ε (F.g t) z + v < R.ratio ε (F.j t) z := by
  let M := R.ratio ε (F.g t) z
  have hp' : 0 < M := hp
  have hs := R.sum_pos he hz.1 hz.2
  have hf := F.coeff ht
  have hi (x : ℝ) (hx : x ∈ levels) : F.a t x ∈ Icc k K :=
    ⟨hf.lower _ (levels_open hx),hf.upper _ (levels_open hx)⟩
  have hu := R.pair_at (shapePotential_smooth (F.g_smooth ht))
    (fun _ hx => shapePotential_even (fun _ hy => even_open (F.slice (F.incl ht)).even hy) hx)
    (shapePotential_zero _) he hz.1 hz.2 (hi _ hz.1) (hi _ hz.2) hp'.le
    (div_mul_cancel₀ _ hs.ne').symm (fun u hu w hw =>
      (div_le_iff₀ (R.sum_pos he hu hw)).mp (hm (u,w) ⟨hu,hw⟩))
  refine ⟨_,((F.potential_pde ht hz.1).fun_sub (F.potential_pde ht hz.2)).div_const
    (R.P ε z.1+R.P ε z.2),?_⟩
  change R.γ*M+_ < _ / _
  apply (lt_div_iff₀ hs).mpr
  rw [add_mul,div_mul_cancel₀ _ hs.ne']
  linarith only [hu,mul_pos (mul_pos R.decay hp') hs]

end Envelope

end Mix

end PeriodicFronts

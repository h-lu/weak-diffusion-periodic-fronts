module
public import Solutions.MixEnergyGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial expansion and reflection of the energy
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

theorem E_smooth (hg : Smooth g) : Smooth (D.E g) :=
  ((contDiffOn_const.mul ((shapePotential_smooth hg).pow 2)).add
    (contDiffOn_const.mul ((level_primitive_smooth hg).pow 2))).add ((density_smooth hg).pow 2)

theorem E_even (hg : Slice α g) (hx : x ∈ openLevels) : D.E g |x| = D.E g x := by
  unfold E
  rw [shapePotential_even (fun _ hu => even_open hg.even hu) hx]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,primitive_even hg.even hx,neg_sq]
  simp only [density,B,neg_sq,even_open hg.even hx]

theorem dxx_E (hg : Smooth g) (hx : x ∈ openLevels) :
    dxx (D.E g) x = D.L*(2*shapePotential g x*dxx (shapePotential g) x +
      2*(dx (shapePotential g) x)^2) + D.N*(2*anchored g x*dxx (anchored g) x +
      2*density g x^2) + (2*density g x*dxx (density g) x + 2*(dx (density g) x)^2) := by
  have hh : Smooth (fun y => shapePotential g y^2) := (shapePotential_smooth hg).pow 2
  have hp : Smooth (fun y => anchored g y^2) := (level_primitive_smooth hg).pow 2
  have hq : Smooth (fun y => density g y^2) := (density_smooth hg).pow 2
  have hl : Smooth (fun y => D.L*shapePotential g y^2) := contDiffOn_const.mul hh
  have hn : Smooth (fun y => D.N*anchored g y^2) := contDiffOn_const.mul hp
  unfold E
  rw [dxx_add (f := fun y => D.L*shapePotential g y^2+D.N*anchored g y^2)
    (hl.add hn) hq hx,dxx_add hl hn hx,dxx_scale hh hx,dxx_scale hp hx,
    dxx_sq (shapePotential_smooth hg) hx,dxx_sq (level_primitive_smooth hg) hx,
    dxx_sq (density_smooth hg) hx,dx_anchored hg.continuousOn hx]

theorem E_test (R : Envelope α k K) (he : 0 ≤ ε) (hg : Slice α g) (hs : Smooth g)
    (hx : x ∈ levels) (hm : ∀ y ∈ levels, D.quotient R ε g y ≤ D.quotient R ε g x) :
    dxx (D.E g) x ≤ 20*D.E g x := by
  let M := D.quotient R ε g x
  have hu (y : ℝ) (hy : y ∈ levels) : D.amp g y ≤ M*R.P ε y :=
    (div_le_iff₀ (R.P_pos he (levels_open hy))).mp (hm y hy)
  have hh : M*R.P ε x = D.amp g x :=
    div_mul_cancel₀ _ (R.P_pos he (levels_open hx)).ne'
  have hh' : M^2*R.P ε x^2 = D.E g x := by rw [← mul_pow,hh,D.amp_sq]
  have hp : Smooth (fun y => R.P ε y^2) := (R.P_smooth ε).pow 2
  have hf : Smooth (fun y => M^2*R.P ε y^2) := contDiffOn_const.mul hp
  have hv : IsLocalMax (fun y => D.E g y - M^2*R.P ε y^2) x := by
    refine even_max (fun _ hy => by rw [D.E_even hg hy,R.P_even]) hx ?_
    intro y hy
    have hh := pow_le_pow_left₀ (D.amp_nonneg g y) (hu y hy) 2
    rw [D.amp_sq,mul_pow] at hh
    rw [hh',sub_self]
    exact sub_nonpos.mpr hh
  have hi := levels_open hx
  have ht : dxx (fun y => D.E g y-M^2*R.P ε y^2) x ≤ 0 :=
    (maximum ((D.E_smooth hs).sub hf) hi hv).2
  rw [dxx_sub (D.E_smooth hs) hf hi,dxx_scale hp hi] at ht
  linarith only [ht,hh',mul_le_mul_of_nonneg_left (R.dxx_P_sq_le he hi) (sq_nonneg M)]

end Scales

end Mix

end PeriodicFronts

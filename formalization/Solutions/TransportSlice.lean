module
public import Solutions.TransportSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the sign inequality with the two endpoint currents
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

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

def Budget (ε T D : ℝ) (h β j W P : ST) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) T, ∀ l r : ℝ, l ≤ r →
    (∫ x in Icc l r, price ε h β j W P t x) ≤ D

theorem Drift.price_reg (d : Drift ε h β j) (w : Test W P) :
    OnStrips (price ε h β j W P) :=
  ((d.adjoint_reg w).mul (strip_abs d.smooth.zero)).add
    (w.smooth.zero.mul (strip_abs d.source))

theorem Drift.slice (d : Drift ε h β j) (w : Test W P) (hb : Budget ε T D h β j W P)
    (ht : t ∈ Ioc (0:ℝ) T) (he : 0 < e) (hr : l ≤ r)
    (hl : ∀ x, loss ε β W P t x ≤ C) :
    (∫ x in Icc l r, productRate ε e h β j W P t x) ≤
      current ε e β W h t r - current ε e β W h t l + D + (r-l)*(C*e) := by
  let g := productRate ε e h β j W P t
  let p := price ε h β j W P t
  let v := current ε e β W h t
  have hg : IntegrableOn g (Icc l r) :=
    (continuousOn_univ.mp (Radial.section_cont (d.rate_joint w he) ht.1)).integrableOn_Icc
  have hp : IntegrableOn p (Icc l r) := ((d.price_reg w).space ht.1).integrableOn_Icc
  have hc : IntegrableOn (fun _ => C*e) (Icc l r) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hv : Continuous v :=
    continuous_iff_continuousAt.mpr fun x => (d.current_deriv w he ht.1 x).continuousAt
  have hi : (∫ x in l..r, g x-p x-C*e) ≤ v r - v l := by
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hr hv.continuousOn
      (g' := divergence ε e β W h t)
      (fun x _ => (d.current_deriv w he ht.1 x).hasDerivWithinAt)
      ((hg.sub hp).sub hc) ?_
    intro x _
    change g x-p x-C*e ≤ _
    unfold g p
    linarith only [d.pointwise w he ht.1 x,mul_le_mul_of_nonneg_right (hl x) he.le]
  have hd : IntegrableOn (fun x => g x-p x) (Icc l r) := hg.sub hp
  rw [intervalIntegral.integral_of_le hr,← integral_Icc_eq_integral_Ioc,
    integral_sub hd hc,integral_sub hg hp,setIntegral_const,
    Real.volume_real_Icc_of_le hr,smul_eq_mul] at hi
  dsimp only [g,p,v] at hi
  linarith only [hi,hb _ ht _ _ hr]

end Transport

end Attract

end PeriodicFronts

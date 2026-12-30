module
public import Solutions.TransportStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The integrated transport inequality before removal of the smooth approximation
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

def load (e l r : ℝ) (W h : ST) (u : ℝ) :=
  ∫ x in Icc l r, W u x * soft e (h u x)

def endIntegral (s t : ℝ) (h : ST) (x : ℝ) := ∫ u in s..t, edge h u x

theorem Drift.account_cont (d : Drift ε h β j) (hs : 0 < s) (t D C e l r : ℝ) :
    ContinuousOn (account D C e l r h) (Icc s t) :=
  (continuousOn_const.mul ((d.edge_cont hs t r).add (d.edge_cont hs t l))).add continuousOn_const

theorem Drift.account_eq (d : Drift ε h β j) (hs : 0 < s) (hst : s ≤ t)
    (D C e l r : ℝ) :
    (∫ u in s..t, account D C e l r h u) =
      C*(endIntegral s t h r + endIntegral s t h l) + (t-s)*allowance D C e l r := by
  have h₁ := (d.edge_cont hs t r).integrableOn_Icc (μ := volume)
  have h₂ := (d.edge_cont hs t l).integrableOn_Icc (μ := volume)
  have h₃ : IntegrableOn (fun u => edge h u r + edge h u l) (Icc s t) := h₁.add h₂
  have h₄ : IntegrableOn (fun _ => allowance D C e l r) (Icc s t) :=
    integrableOn_const measure_Icc_lt_top.ne
  unfold account endIntegral
  simp only [intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc]
  rw [integral_add (h₃.const_mul C) h₄,integral_const_mul,integral_add h₁ h₂,
    setIntegral_const,Real.volume_real_Icc_of_le hst,smul_eq_mul]

theorem Drift.rectangle (d : Drift ε h β j) (w : Test W P)
    (hb : Budget ε T D h β j W P) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ T)
    (he : 0 < e) (hc : Limits ε s t C β W P) (hr : l ≤ r) :
    load e l r W h t - load e l r W h s ≤
      C*(endIntegral s t h r + endIntegral s t h l) + (t-s)*allowance D C e l r := by
  rw [← d.account_eq hs hst]
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst ?_
    (g' := fun u => ∫ x in Icc l r, productRate ε e h β j W P u x)
    (fun u hu => (d.amount_time w he (hs.trans hu.1) l r).hasDerivWithinAt)
    (d.account_cont hs _ _ _ _ _ _).integrableOn_Icc
    (fun _ hu => d.account_le w hb hs ht he hc hr (Ioo_subset_Icc_self hu))
  exact fun _ hu => (d.amount_time w he (hs.trans_le hu.1) l r).continuousAt.continuousWithinAt

end Transport

end Attract

end PeriodicFronts

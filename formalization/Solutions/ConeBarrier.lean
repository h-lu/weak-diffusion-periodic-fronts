module
public import Solutions.PrimitiveEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exponential-in-time barrier for the actual primitive difference
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {a b C M H K : ℝ} {u : ST}

def charge (K b : ℝ) : ST := fun t _ => K/16 * exp (112*(t-b))

theorem charge_contact (K b t x : ℝ) :
    ContactDerivatives (charge K b) t x (7*K * exp (112*(t-b))) (fun _ => 0) 0 :=
  ⟨(((((hasDerivAt_id' t).sub_const b).const_mul 112).exp).const_mul (K/16)
    ).congr_deriv (by ring),Eventually.of_forall fun y => hasDerivAt_const y _,
    hasDerivAt_const x _⟩

theorem exp_upper (hε : 0 < ε) (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (univ : Set ℝ)))
    (hb : ∀ t ∈ Icc a b, ∀ x, u t x ≤ C) (h₀ : ∀ x, u a x ≤ H)
    (hd : ∀ t ∈ Ioc a b, ∀ x, ∃ (p : ℝ) (g : ℝ → ℝ) (q V : ℝ),
      ContactDerivatives u t x p g q ∧ |V| ≤ M ∧
        p - (ε*q+V*g x) ≤ 7*K*exp (112*(t-b)))
    (hab : a ≤ b) (x : ℝ) : u b x ≤ H+K/16 := by
  have he : Continuous (Function.uncurry (charge K b)) := by
    unfold Function.uncurry charge
    fun_prop
  have hq (t z : ℝ) : 0 ≤ charge K b t z := by unfold charge; positivity
  have hu : ∀ t ∈ Icc a b, ∀ z, u t z - charge K b t z ≤ H + 0*(t-a) := by
    apply parabolic_upper (u := fun t z => u t z - charge K b t z) hε hM hH le_rfl
      (hc.sub he.continuousOn) (C := C)
    · exact fun t ht z => (sub_le_self _ (hq t z)).trans (hb t ht z)
    · exact fun z => (sub_le_self _ (hq a z)).trans (h₀ z)
    intro t ht z _
    obtain ⟨p,g,q,V,hp,hv,hr⟩ := hd t ht z
    refine ⟨_,_,_,V,hp.sub (charge_contact K b t z),hv,?_⟩
    linarith only [hr]
  simpa [charge,sub_le_iff_le_add] using hu b (right_mem_Icc.mpr hab) x

theorem exp_both (hε : 0 < ε) (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (univ : Set ℝ)))
    (hb : ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ C) (h₀ : ∀ x, |u a x| ≤ H)
    (hd : ∀ t ∈ Ioc a b, ∀ x, ∃ (p : ℝ) (g : ℝ → ℝ) (q V : ℝ),
      ContactDerivatives u t x p g q ∧ |V| ≤ M ∧
        |p - (ε*q+V*g x)| ≤ 7*K*exp (112*(t-b)))
    (hab : a ≤ b) (x : ℝ) : |u b x| ≤ H+K/16 := by
  rw [abs_le]
  constructor
  · apply neg_le.mp
    refine exp_upper (u := fun t z => -u t z) hε hM hH hK hc.neg
      (fun t ht z => (neg_le_abs _).trans (hb t ht z))
      (fun z => (neg_le_abs _).trans (h₀ z)) ?_ hab x
    intro t ht z
    obtain ⟨p,g,q,V,hp,hv,hr⟩ := hd t ht z
    refine ⟨_,_,_,V,hp.neg,hv,?_⟩
    linarith only [(abs_le.mp hr).1]
  refine exp_upper hε hM hH hK hc
    (fun t ht z => (le_abs_self _).trans (hb t ht z))
    (fun z => (le_abs_self _).trans (h₀ z)) ?_ hab x
  intro t ht z
  obtain ⟨p,g,q,V,hp,hv,hr⟩ := hd t ht z
  exact ⟨_,_,_,V,hp,hv,(abs_le.mp hr).2⟩

end FieldCone
end PeriodicFronts

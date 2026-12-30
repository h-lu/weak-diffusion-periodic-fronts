module
public import Solutions.ReturnOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single pair of opposite field crossings forces the least period
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {r a b T : ℝ} {Y : ℝ → X d}

theorem ClassicalOn.equal_field_deriv (h : ClassicalOn ε η univ Y) (he : Y a = Y b) :
    deriv (electric Y) a = deriv (electric Y) b := by
  rw [(h.field_deriv a).deriv,(h.field_deriv b).deriv,electric,sensor,he]
  rfl

theorem Circuit.least (h : Circuit Y T) (hc : ClassicalOn ε η univ Y)
    (hp : Function.Periodic Y T) : LeastPeriod Y T := by
  obtain ⟨a,b,hab,hb,ha,ha',_,hb',_,_,hl,hr⟩ := h
  refine ⟨by linarith only [hab,hb],hp,?_⟩
  intro u hu he
  by_contra! ht
  have hz : electric Y (a+u) = 0 := (congrArg (fun p => field (base p)) (he a)).trans ha
  rcases lt_trichotomy (a+u) b with h₁|h₁|h₁
  · exact (hl _ ⟨lt_add_of_pos_right _ hu,h₁⟩).ne' hz
  · have hd := hc.equal_field_deriv (he a)
    rw [h₁] at hd
    exact (hb'.trans ha').ne hd
  exact (hr _ ⟨h₁,by linarith only [ht]⟩).ne hz

namespace ClosedTurn

theorem positive (h : ClosedTurn ε η Y T) : 0 < T := by
  obtain ⟨_,_,hl,hr⟩ := h.sections
  exact hl.later.trans hr.later

theorem regular (h : ClosedTurn ε η Y T) : RegularPeriodic ε η Y :=
  ⟨h.classical,T,h.positive,h.periodic⟩

theorem start (h : ClosedTurn ε η Y T) : electric Y 0 = jMinus := by
  obtain ⟨_,_,_,hr⟩ := h.sections
  have he := h.periodic 0
  rw [zero_add] at he
  exact (congrArg (fun p => field (base p)) he.symm).trans hr.left_eq

theorem orbit (h : ClosedTurn ε η Y T) : Orbit ε η Y := by
  obtain ⟨_,b,hl,_⟩ := h.sections
  refine ⟨h.regular,0,b,fun he => arrivals_order.ne ?_⟩
  exact h.start.symm.trans ((congrArg (fun p => field (base p)) he).trans hl.endpoint)

theorem circuit (h : ClosedTurn ε η Y T) : Circuit Y T := by
  obtain ⟨r,b,hl,hr⟩ := h.sections
  obtain ⟨u,hu,eu,du,hu₁,hu₂⟩ := hl.zero
  obtain ⟨v,hv,ev,dv,hv₁,hv₂⟩ := hr.zero
  have e₀ : electric Y v = 0 := neg_eq_zero.mp ev
  have d₀ : deriv (electric Y) v < 0 :=
    neg_pos.mp (dv.trans_eq (h.classical.field_deriv v).differentiableAt.hasDerivAt.neg.deriv)
  have he (t : ℝ) : electric Y (t+T) = electric Y t :=
    congrArg (fun p => field (base p)) (h.periodic t)
  refine ⟨u,v,hu.2.trans hv.1,by linarith only [hu.1,hv.2],eu,du,e₀,d₀,(he u).trans eu,
    du.trans_eq (h.classical.equal_field_deriv (h.periodic u)).symm,?_,?_⟩
  · intro t ht
    rcases le_total t b with h₁|h₁
    · exact hu₂ t ⟨ht.1,h₁⟩
    exact neg_neg_iff_pos.mp (hv₁ t ⟨h₁,ht.2⟩)
  intro t ht
  rcases le_total t T with h₁|h₁
  · exact neg_pos.mp (hv₂ t ⟨ht.1,h₁⟩)
  have hh := he (t-T)
  rw [sub_add_cancel] at hh
  rw [hh]
  exact hu₁ _ ⟨sub_nonneg.mpr h₁,by linarith only [ht.2]⟩

theorem least (h : ClosedTurn ε η Y T) : LeastPeriod Y T :=
  h.circuit.least h.classical h.periodic

theorem complete (h : ClosedTurn ε η Y T) (hε : 0 < ε) (hη : 0 < η) :
    CompleteIn ε η (range Y) Y :=
  ⟨h.classical,fun t => ⟨mem_range_self t,h.regular.rigid hε hη t⟩⟩

theorem invariant (h : ClosedTurn ε η Y T) (hε : 0 < ε) (hη : 0 < η) :
    Invariant ε η (range Y) := by
  have he := (dynamics d hε hη).invariant hε hη (base (Y 0))
  rwa [(physical_flow _ hε hη).omega_periodic h.regular] at he

end ClosedTurn
end PeriodicFronts


module
public import Solutions.PastOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial bootstrap on every translate of a physical history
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

open Family

theorem reference_coeff (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hn : FullProfile ε Φ n) (l : ℝ) : Coefficient (refN n l) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry (refN n l)) :=
    hn.smooth.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have hu : OnStrips (refN n l) := by
    refine ⟨hs.continuous.continuousOn,fun a b _ => ⟨1,zero_le_one,fun t _ x => ?_⟩⟩
    obtain ⟨ha,hb⟩ := hn.interior (l+t) x
    rw [refN,abs_of_pos ha]
    exact hb.le
  have hr : Restarts ε (refN n l) (flux (F ∘ electric (translates Φ l)) (refN n l)) := by
    intro s t _ ht x
    have hh := (step_reference hε hη hc hn.classical (l+s) ht).eqn x
    simpa only [refN,response,currentAt,translates,flux,Function.comp_apply,electric,
      add_zero,add_assoc] using! hh
  have ha : Continuous (F ∘ electric (translates Φ l)) :=
    continuous_const.mul (hc.1.field_cont.comp (continuous_const.add continuous_id'))
  exact ⟨hs,(show SmoothStrips ε _ _ from hr.all_orders hε ha.continuousOn hu).strips⟩

def Vector.shift (A : Vector) (l : ℝ) : Vector where
  e t := A.e (l+t)
  G := refN A.G l
  h := refN A.h l
  k := refN A.k l

variable {A : Vector}

theorem Vector.Linear.shift (h : A.Linear ε η f n) (l : ℝ) :
    (A.shift l).Linear ε η (fun t => f (l+t)) (refN n l) := by
  have hc : Continuous (fun p : ℝ × ℝ => (l+p.1,p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  refine ⟨h.charge.comp (continuous_const.add continuous_id'),h.mass.comp hc,h.first.comp hc,
    h.second.comp hc,fun t => ?_⟩
  have hh := h.law (l+t)
  exact ⟨hh.electric.comp_const_add l t,fun x => (hh.mass x).comp_const_add l t,
    hh.first,hh.second⟩

theorem Vector.regular (hε : 0 < ε) (hf : ContDiff ℝ ∞ f) (hn : Coefficient n)
    (ha : A.Linear ε η f n) (hs : OnStrips A.h)
    (he : Restarts ε A.h (A.transport f n n)) : Regular ε A.e A.h := by
  have hh : Term A.e A.h 0 n := .coeff hn
  have hu : Term A.e A.h 0 (fun t _ => F (f t)) :=
    .coeff (.of_field (contDiff_const.mul hf))
  exact PastFlow.regular hε ha.charge.continuousOn hs
    (((hu.mul (((Term.const 1).sub hh).sub hh)).mul (.state le_rfl)).add
      (((Term.const 28).mul .input).mul (hh.mul ((Term.const 1).sub hh)))) he

theorem History.regular (h : History ε η ν T s Φ n A) (hε : 0 < ε)
    (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hm : A.Mild ε (electric (translates Φ s)) (refN n s)) (l : ℝ) :
    Regular ε (A.shift l).e (A.shift l).h := by
  have hn : Coefficient (refN (refN n s) l) := by
    rw [show refN (refN n s) l = refN n (s+l) by funext t; simp only [refN,add_assoc]]
    exact reference_coeff hε hη hc h.profile (s+l)
  obtain ⟨hb,he⟩ := hm l
  exact Vector.regular hε ((hc.1.electric_smooth hε hη).comp
    (contDiff_const.add (contDiff_const.add contDiff_id))) hn (h.linear.shift l) hb he

end PastFlow

end Attract

end PeriodicFronts

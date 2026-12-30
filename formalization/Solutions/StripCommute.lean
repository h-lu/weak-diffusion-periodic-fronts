module
public import Solutions.StripBlend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial jets commute with the left time derivative of a matched mode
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


theorem blend_rate (ha : ContDiff ℝ ∞ (Function.uncurry n))
    (hb : ContDiff ℝ ∞ (Function.uncurry m₀)) (hf : HasDerivWithinAt f v (Iic t) t)
    (x : ℝ) :
    HasDerivWithinAt (fun u => n u x + f u*m₀ u x)
      (temporal n t x + v*m₀ t x + f t*temporal m₀ t x) (Iic t) t := by
  rw [add_assoc]
  exact (temporal_deriv ha t x).hasDerivWithinAt.fun_add
    (hf.fun_mul (temporal_deriv hb t x).hasDerivWithinAt)

theorem Blend.left (h : Blend n f) (hf : HasDerivWithinAt f v (Iic t) t)
    (hn : ∀ x, HasDerivWithinAt (fun u => n u x) (g x) (Iic t) t) : Left n g t := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have hg : g = fun x => temporal a t x + v*b t x + f t*temporal b t x := by
    ext x
    have hd := hn x
    simp only [he] at hd
    exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hd (blend_rate ha hb hf x)
  intro i x
  have hj (u : ℝ) : dx i n u x = dx i a u x + f u*dx i b u x := by
    rw [dx,show n u = _ from funext (he u)]
    exact iter_add (slice ha u) (slice hb u) _ _ _
  rw [hg,iter_add ((temporal_smooth ha t).add (contDiff_const.mul (slice hb t)))
    (temporal_smooth hb t) (f t),iter_add (temporal_smooth ha t) (slice hb t) v,add_assoc]
  simp only [hj]
  exact (commute ha (temporal_deriv ha) i t x).hasDerivWithinAt.fun_add
    (hf.fun_mul (commute hb (temporal_deriv hb) i t x).hasDerivWithinAt)

theorem Blend.slow (h : Blend n f) (ε : ℝ) :
    Blend (fun t => n (t/ε)) (fun t => f (t/ε)) := by
  obtain ⟨a,b,ha,hb,hh⟩ := h
  exact ⟨(fun t => a (t/ε)),(fun t => b (t/ε)),
    ha.comp ((contDiff_fst.div_const _).prodMk contDiff_snd),
    hb.comp ((contDiff_fst.div_const _).prodMk contDiff_snd),fun t => hh (t/ε)⟩

theorem Blend.scale (h : Blend n f) (c : ℝ) :
    Blend (fun t x => c*n t x) f := by
  obtain ⟨a,b,ha,hb,hh⟩ := h
  refine ⟨(fun t x => c*a t x),(fun t x => c*b t x),contDiff_const.mul ha,
    contDiff_const.mul hb,fun t x => ?_⟩
  simp only [hh]
  ring


end Interior

end PastFlow

end Attract

end PeriodicFronts

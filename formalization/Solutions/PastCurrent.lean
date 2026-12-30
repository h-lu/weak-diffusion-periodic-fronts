module
public import Solutions.PastTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact cumulative and field laws at positive times and on the reference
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

structure Slice (ε η : ℝ) (Y : ℝ → X d) (n : ST) (t : ℝ) : Prop where
  ae : n t =ᵐ[volume] density (base (Y t))
  smooth : ContDiff ℝ 2 (n t)
  range : ∀ x, n t x ∈ Icc (0:ℝ) 1
  field : HasDerivAt (electric Y) (feedback (base (Y t))/η) t
  mass : ∀ x, HasDerivAt (fun s => cumulative (Y s) x)
    (F (electric Y t)*(n t x*(1-n t x))+ε*deriv (n t) x) t

theorem Slice.space (h : Slice ε η Y n t) (x : ℝ) :
    HasDerivAt (cumulative (Y t)) (n t x) x := by
  have he : cumulative (Y t) = fun y => observe (base (Y t))/4 + anchored (n t) y := by
    ext y
    exact congrArg (observe (base (Y t))/4 + ·)
      (intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae h.ae.symm))
  rw [he]
  exact (anchored_deriv h.smooth.continuous x).const_add _

theorem Slice.translate (h : Slice ε η Y n (s+t)) :
    Slice ε η (translates Y s) (fun r => n (s+r)) t := by
  have hd := (hasDerivAt_id' t).const_add s
  exact ⟨h.ae,h.smooth,h.range,(h.field.comp t hd).congr_deriv (mul_one _),
    fun x => ((h.mass x).comp t hd).congr_deriv (mul_one _)⟩

theorem slice_evolve (hε : 0 < ε) (hη : 0 < η) (p : X d) (ht : 0 < t) :
    Slice ε η (evolveX hε hη (base p)) (evolveN hε hη (base p)) t := by
  have hp := positive_evolve hε hη p
  refine ⟨hp.ae t ht,hp.reg.contDiff ht,hp.range t ht,evolveX_field_deriv hε hη _ ht,?_⟩
  intro x
  have ha := half_pos ht
  have hb := half_lt_self ht
  have hh := evolveN_hasProfile hε hη (base p)
  refine ((hh.primitive_time ha hb x).add_const
    (observe (evolveD hε hη (base p) (t/2))/4)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · rw [electric,evolveX_base hε hη _ ht]
    rfl
  filter_upwards [Ioi_mem_nhds hb] with r hr
  have hr' : t/2 < r := hr
  have hj := observation_balance hε hη (base p) ha hr'.le
  have he : anchored (density (evolveD hε hη (base p) r)) x =
      anchored (evolveN hε hη (base p) r) x :=
    intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae (evolveN_ae hε hη _ (ha.trans hr')).symm)
  rw [cumulative,evolveX_base hε hη _ (ha.trans hr'),he,primitive,anchorFlux]
  unfold amplitude at hj
  unfold coeff
  linarith only [hj]

theorem slice_periodic (hε : 0 < ε) (hη : 0 < η)
    (hc : ClassicalOn ε η univ Φ) (hn : ClassicalDensity ε univ Φ n) (t : ℝ) :
    Slice ε η Φ n t := by
  have ht := hn.2.2.2.2 t (mem_univ _)
  refine ⟨ht.1,ht.2.1,fun x => (ht.2.2.2.2 x).1,hc.2.2.1 t (mem_univ _),?_⟩
  let a := t-1
  have ha : 0 < t-a := by unfold a; linarith
  have hp := slice_evolve hε hη (Φ a) ha
  have hu := (positive_translate hε hη hc a).unique_shift hn ha
  rw [add_sub_cancel] at hu
  intro x
  have he := (hp.mass x).comp_sub_const t a
  rw [hu,electric,evolveX_complete hε hη hc a ha.le,add_sub_cancel] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (sub_pos.mp ha)] with r hr
  rw [evolveX_complete hε hη hc a (sub_nonneg.mpr (le_of_lt hr)),add_sub_cancel]

end PastFlow

end Attract

end PeriodicFronts

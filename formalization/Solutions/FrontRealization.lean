module
public import Solutions.InverseFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The signed mass and observation of a reconstructed inverse profile
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff Pointwise
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

theorem FrontShapeAt.data (h : FrontShapeAt d f)
    (hi : IntegrableOn (fun x => f (d-x)) (Ioi (0:ℝ))) (E : ℝ) :
    ∃ p : D d, Front p ∧ field p = E ∧ frontN p = f := by
  let u (x : ℝ) := f (d+x) - step x
  have hu : Integrable u := by
    apply integrable_halves (d := 0)
    · have hj : IntegrableOn (fun x => f (d-x)) (Ici (0:ℝ)) := by
        rwa [IntegrableOn,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      have hk := hj.comp_neg
      rw [show -Ici (0:ℝ) = Iic 0 by ext x; simp] at hk
      exact hk.congr_fun (fun x hx => by
        simp [u,step,not_lt.mpr (show x ≤ 0 from hx)]) measurableSet_Iic
    exact hi.neg.congr_fun (fun x hx => by
      simp only [Pi.neg_apply,u,step,ite_eq_left (show 0 < x from hx),h.reflect]
      ring) measurableSet_Ioi
  have hm : (∫ x, u x) = 0 := by
    have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    have he : (fun x => u (-x)) =ᵐ[volume] (fun x => -u x) := by
      filter_upwards [hn] with x hx
      rcases lt_or_gt_of_ne hx with hl|hl <;>
        simp [u,step,← sub_eq_add_neg,h.reflect,hl,not_lt.mpr hl.le]
    have hg := integral_congr_ae he
    rw [integral_neg_eq_self u volume,integral_neg] at hg
    linarith
  have he : (fun x => f x-step x) = (fun x => u (x-d)) + (fun x => step (x-d)-step x) := by
    funext x
    simp only [Pi.add_apply,u,add_sub_cancel]
    ring
  obtain ⟨p,hp,hE⟩ := (data_iff (d := d) f E).mpr (by
    refine ⟨Eventually.of_forall fun x => Ioo_subset_Icc_self (h.interior x),?_⟩
    rw [he,integral_add' (hu.comp_sub_right _) (step_integrable _),
      integral_sub_right_eq_self,hm,step_mass,zero_add]
    exact ⟨(hu.comp_sub_right _).add (step_integrable _),rfl⟩)
  exact ⟨p,h.front hp.symm,hE,frontN_version h.diff.continuous hp.symm⟩

namespace InverseFront
variable {Q V L : ℝ → ℝ}

theorem realize (h : InverseFront Q V) (hd : ∀ y ∈ levels, HasDerivAt L (-2*Q y) y)
    (hl : Tendsto L (𝓝[<] 1) (𝓝 0)) (d E : ℝ) :
    ∃ p : D d, Front p ∧ field p = E ∧
      (∀ y ∈ openLevels, frontQ p y = Q y) ∧ (∀ y ∈ openLevels, frontV p y = V y) ∧
      ∀ y ∈ levels, frontCost p y = L y := by
  let m := fromLevels Q
  let G (x : ℝ) := (2*(1-m x)*x - L (m x))/4
  have hg (x : ℝ) (hx : x ∈ Ici 0) : HasDerivAt G (frontFrom d Q (d-x)) x := by
    have hy : m x ∈ levels := ⟨h.rev_zero.ge.trans (h.rev_inc.monotone hx),(h.mem _).2⟩
    have hv := h.rev_deriv x
    refine (((((hv.const_sub 1).const_mul 2).fun_mul (hasDerivAt_id' x)).fun_sub
      ((hd _ hy).comp x hv)).div_const 4).congr_deriv ?_
    unfold m
    rw [h.apply,frontFrom,sub_right_comm,sub_self,zero_sub,h.rev_odd]
    ring
  have hs : Tendsto G atTop (𝓝 0) := by
    have hu := (((h.edge.comp h.rev_top).const_mul 2).sub (hl.comp h.rev_top)).div_const 4
    rw [mul_zero,sub_zero,zero_div] at hu
    refine hu.congr fun x => ?_
    simp only [G,m,Function.comp_apply,h.apply,mul_assoc]
  have hf := h.shape d
  have hi := integrableOn_Ioi_deriv_of_nonneg' hg (fun x _ => (hf.interior (d-x)).1.le) hs
  obtain ⟨p,hp,hE,he⟩ := hf.data hi E
  have hQ : ∀ y ∈ openLevels, frontQ p y = Q y := fun _ hy => h.Q_eq he hy
  refine ⟨p,hp,hE,hQ,?_,fun _ hy => hp.cost_eq (fun y hy => by
    rw [hQ y (levels_open hy)]; exact hd y hy) hl hy⟩
  intro y hy
  exact (hp.Q_deriv hy).unique ((h.deriv y hy).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds hy) hQ))

end InverseFront
end PeriodicFronts


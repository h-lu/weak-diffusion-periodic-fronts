module
public import Solutions.FrontPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive-time inverse differentiation on the section flow
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {P : ℝ → D d}

structure Forward (ε η : ℝ) (P : ℝ → D d) : Prop where
  visc : 0 < ε
  relax : 0 < η
  start : Front (P 0)
  flow : ∀ t, P t = evolveD visc relax (P 0) t

theorem Front.forward (hp : Front p) (hε : 0 < ε) (hη : 0 < η) :
    Forward ε η (evolveD hε hη p) :=
  ⟨hε,hη,by rwa [evolveD_zero],fun t => by rw [evolveD_zero]⟩

namespace Forward

theorem mild (h : Forward ε η P) : Mild ε η (P 0) P := by
  have ht := evolveD_mild h.visc h.relax (P 0)
  rwa [← funext h.flow] at ht

theorem front (h : Forward ε η P) (t : ℝ) : Front (P t) := by
  rcases le_total 0 t with ht|ht
  · rw [h.flow t]
    exact h.start.future h.visc h.relax ht
  have he : P t = P 0 := (h.flow _).trans (Subtype.ext (ambientFlow_neg h.visc h.relax _ ht))
  rw [he]
  exact h.start

theorem cont (h : Forward ε η P) : Continuous P := by
  have hc : Continuous (fun t => P (max t 0)) :=
    h.mild.2.1.comp_continuous (continuous_id'.max continuous_const) (fun t => le_max_right _ _)
  convert hc using 1
  funext t
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht]
  rw [max_eq_right ht]
  exact (h.flow _).trans (Subtype.ext (ambientFlow_neg h.visc h.relax _ ht))

theorem field_cont (h : Forward ε η P) : Continuous (field ∘ P) := (continuous_field d).comp h.cont

theorem sensor_cont (h : Forward ε η P) : Continuous (observe ∘ P) :=
  (continuous_observe d).comp h.cont

theorem field_deriv (h : Forward ε η P) (ht : 0 < t) :
    HasDerivAt (field ∘ P) (beta*(R (field (P t))-observe (P t))/η) t := by
  have he := evolveD_field_deriv h.visc h.relax (P 0) ht
  rw [← funext h.flow] at he
  exact he

theorem N_eq (h : Forward ε η P) (ht : 0 < t) :
    frontN (P t) = evolveN h.visc h.relax (P 0) t :=
  frontN_version ((evolveN_regular h.visc h.relax (P 0)).zero.space ht)
    (by rw [h.flow t]; exact evolveN_ae _ _ _ ht)

theorem smooth (h : Forward ε η P) (ht : 0 < t) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (frontN ∘ P)) (t,x) := by
  have ho : forwardStrip ∈ 𝓝 (t,x) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩
  refine ((evolveN_joint h.visc h.relax (P 0)).contDiffAt ho).congr_of_eventuallyEq ?_
  filter_upwards [ho] with z hz
  exact congrFun (h.N_eq hz.1) z.2

theorem level_smooth (h : Forward ε η P) (ht : 0 < t) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (frontLevel ∘ P)) (t,x) :=
  (contDiffAt_const.mul ((h.smooth ht (d+x)).comp (t,x)
    (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd)))).sub contDiffAt_const

theorem Q_smooth (h : Forward ε η P) (ht : 0 < t) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (Function.uncurry (frontQ ∘ P)) (t,y) := by
  let x := frontQ (P t) y
  let G := fun z : ℝ × ℝ => (z.1,frontQ (P z.1) z.2)
  have he : Function.LeftInverse G (fun z => (z.1,Function.uncurry (frontLevel ∘ P) z)) :=
    fun z => Prod.ext rfl ((h.front _).Q_level _)
  have hd := h.level_smooth ht x
  have hb := (deriv_space_component (hd.differentiableAt (by simp))).unique
    ((h.front t).level_deriv x)
  have hi := triangular_inverse_smooth hd he (hb.symm ▸ (mul_pos (by norm_num : (0:ℝ) < 2)
    ((h.front t).pos _)).ne')
  change ContDiffAt ℝ ∞ G (t,frontLevel (P t) (frontQ (P t) y)) at hi
  rw [(h.front t).level_Q hy] at hi
  exact hi.snd

theorem Q_diff (h : Forward ε η P) (ht : 0 < t) (hy : y ∈ openLevels) :
    DifferentiableAt ℝ (fun s => frontQ (P s) y) t :=
  ((h.Q_smooth ht hy).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by simp)

end Forward
end PeriodicFronts


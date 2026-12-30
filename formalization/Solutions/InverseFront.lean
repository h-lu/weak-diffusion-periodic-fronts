module
public import Solutions.SectionCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reconstructing a centred profile from a regular inverse position
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

structure InverseFront (Q V : ℝ → ℝ) : Prop where
  deriv : ∀ y ∈ openLevels, HasDerivAt Q (V y) y
  cont : ∀ y ∈ openLevels, ContinuousAt V y
  pos : ∀ y ∈ openLevels, 0 < V y
  inc : MonotoneOn V levels
  odd : ∀ y ∈ openLevels, Q (-y) = -Q y
  top : Tendsto Q (𝓝[<] 1) atTop
  edge : Tendsto (fun y => (1-y)*Q y) (𝓝[<] 1) (𝓝 0)

theorem Front.inverseFront (h : Front p) : InverseFront (frontQ p) (frontV p) :=
  ⟨fun _ hy => h.Q_deriv hy,fun _ hy => h.V_cont hy,fun y _ => h.V_pos y,h.V_inc,
    fun _ hy => h.Q_odd hy,h.Q_top,h.Q_boundary⟩

def fromLevels (Q : ℝ → ℝ) := Function.invFunOn Q openLevels
def frontFrom (d : ℝ) (Q : ℝ → ℝ) (z : ℝ) := (1 + fromLevels Q (z-d))/2

namespace InverseFront
variable {Q V : ℝ → ℝ}

theorem zero (h : InverseFront Q V) : Q 0 = 0 := by
  have he := h.odd 0 (levels_open zero_level)
  rw [neg_zero] at he
  linarith

theorem even (h : InverseFront Q V) (hy : y ∈ openLevels) : V (-y) = V y := by
  have hy' : -y ∈ openLevels := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have he := (h.deriv _ hy').comp y (hasDerivAt_id' y).fun_neg
  have hu : (Q ∘ fun z => -z) =ᶠ[𝓝 y] -Q :=
    Eventually.mono (isOpen_Ioo.mem_nhds hy) fun z hz => h.odd z hz
  linarith only [he.unique (((h.deriv y hy).neg).congr_of_eventuallyEq hu)]

theorem strict (h : InverseFront Q V) : StrictMonoOn Q openLevels :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun y hy => (h.deriv y hy).continuousAt.continuousWithinAt) (fun y hy => by
      rw [(h.deriv _ (interior_subset hy)).deriv]
      exact h.pos _ (interior_subset hy))

theorem onto (h : InverseFront Q V) (x : ℝ) : x ∈ Q '' openLevels := by
  obtain ⟨b,hb,hu⟩ := (Eventually.and (Ioo_mem_nhdsLT zero_lt_one : ∀ᶠ z in 𝓝[<] (1:ℝ), z ∈ Ioo 0 1)
    (h.top.eventually (eventually_ge_atTop |x|))).exists
  have h₁ : b ∈ openLevels := levels_open (Ioo_subset_Ico_self hb)
  have h₂ : -b ∈ openLevels := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have hc : ContinuousOn Q openLevels := fun z hz => (h.deriv z hz).continuousAt.continuousWithinAt
  exact (isPreconnected_Ioo.intermediate_value h₂ h₁ hc)
    ⟨by rw [h.odd b h₁];linarith only [neg_le_abs x,hu], (le_abs_self x).trans hu⟩

theorem mem (h : InverseFront Q V) (x : ℝ) : fromLevels Q x ∈ openLevels :=
  (Function.invFunOn_pos (h.onto x)).1

theorem apply (h : InverseFront Q V) (x : ℝ) : Q (fromLevels Q x) = x :=
  (Function.invFunOn_pos (h.onto x)).2

theorem cancel (h : InverseFront Q V) (hy : y ∈ openLevels) : fromLevels Q (Q y) = y :=
  h.strict.injOn (h.mem _) hy (h.apply _)

theorem rev_inc (h : InverseFront Q V) : StrictMono (fromLevels Q) :=
  fun x y hxy => (h.strict.lt_iff_lt (h.mem _) (h.mem _)).mp (by rwa [h.apply,h.apply])

theorem rev_zero (h : InverseFront Q V) : fromLevels Q 0 = 0 := by
  simpa only [h.zero] using h.cancel (levels_open zero_level)

theorem rev_odd (h : InverseFront Q V) (x : ℝ) : fromLevels Q (-x) = -fromLevels Q x := by
  have ha := h.mem x
  have hb : -fromLevels Q x ∈ openLevels := ⟨by linarith [ha.2],by linarith [ha.1]⟩
  apply h.strict.injOn (h.mem _) hb
  rw [h.apply,h.odd _ ha,h.apply]

theorem rev_cont (h : InverseFront Q V) : Continuous (fromLevels Q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx := h.mem x
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt ha hx.1)
    have hi : z ∈ openLevels := ⟨(le_max_right _ _).trans_lt hz,hz'.trans hx.2⟩
    have hl := h.strict hi hx hz'
    rw [h.apply] at hl
    filter_upwards [Ioi_mem_nhds hl] with u hu
    have hh := h.rev_inc hu
    rw [h.cancel hi] at hh
    exact ((le_max_left _ _).trans_lt hz).trans hh
  intro a ha
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min ha hx.2)
  have hi : z ∈ openLevels := ⟨hx.1.trans hz,hz'.trans_le (min_le_right _ _)⟩
  have hl := h.strict hx hi hz
  rw [h.apply] at hl
  filter_upwards [Iio_mem_nhds hl] with u hu
  have hh := h.rev_inc hu
  rw [h.cancel hi] at hh
  exact hh.trans (hz'.trans_le (min_le_left _ _))

theorem rev_deriv (h : InverseFront Q V) (x : ℝ) :
    HasDerivAt (fromLevels Q) ((V (fromLevels Q x))⁻¹) x :=
  HasDerivAt.of_local_left_inverse h.rev_cont.continuousAt (h.deriv _ (h.mem x))
    (h.pos _ (h.mem x)).ne' (Eventually.of_forall h.apply)

theorem rev_top (h : InverseFront Q V) :
    Tendsto (fromLevels Q) atTop (𝓝[<] 1) := by
  have hh : ∀ᶠ x in (atTop : Filter ℝ), fromLevels Q x ∈ Iio 1 :=
    Eventually.of_forall fun x => (h.mem x).2
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,hh⟩
  · intro a ha
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt ha (by norm_num : (-1:ℝ)<1))
    filter_upwards [eventually_gt_atTop (Q z)] with x hx
    have he := h.rev_inc hx
    rw [h.cancel (show z ∈ openLevels from ⟨(le_max_right _ _).trans_lt hz,hz'⟩)] at he
    exact ((le_max_left _ _).trans_lt hz).trans he
  exact fun _ hu => hh.mono fun _ hx => (show _ < (1:ℝ) from hx).trans hu


theorem density_deriv (h : InverseFront Q V) (d x : ℝ) :
    HasDerivAt (frontFrom d Q) ((V (fromLevels Q (x-d)))⁻¹/2) x :=
  (((h.rev_deriv _).comp_sub_const x d).const_add 1).div_const 2

theorem shape (h : InverseFront Q V) (d : ℝ) : FrontShapeAt d (frontFrom d Q) := by
  have he : _root_.deriv (frontFrom d Q) = fun x => (V (fromLevels Q (x-d)))⁻¹/2 :=
    funext fun x => (h.density_deriv d x).deriv
  refine ⟨fun x => (h.density_deriv d x).differentiableAt,?_,?_,?_,?_,?_⟩
  · rw [he]
    apply Continuous.div_const
    apply Continuous.inv₀
    · exact continuous_iff_continuousAt.mpr fun x => (h.cont _ (h.mem (x-d))).comp (f := fun z => fromLevels Q (z-d))
        (h.rev_cont.comp (continuous_id'.sub continuous_const)).continuousAt
    exact fun _ => (h.pos _ (h.mem _)).ne'
  · intro x
    rw [(h.density_deriv _ _).deriv]
    exact half_pos (inv_pos.mpr (h.pos _ (h.mem _)))
  · intro x
    have hu := h.mem (x-d)
    unfold frontFrom
    constructor <;> linarith only [hu.1,hu.2]
  · intro x
    rw [frontFrom,frontFrom,sub_right_comm,sub_self,zero_sub,add_sub_cancel_left,h.rev_odd]
    ring
  intro x y hxy
  have hb (z : ℝ) (hz : 0 ≤ z) : fromLevels Q z ∈ levels :=
    ⟨h.rev_zero.ge.trans (h.rev_inc.monotone hz),(h.mem z).2⟩
  have hh := h.inc (hb _ (abs_nonneg x)) (hb _ ((abs_nonneg _).trans hxy))
    (h.rev_inc.monotone hxy)
  have hx : V (fromLevels Q |x|) = V (fromLevels Q x) := by
    rcases le_total 0 x with hl|hl
    · rw [abs_of_nonneg hl]
    rw [abs_of_nonpos hl,h.rev_odd,h.even (h.mem x)]
  rw [hx] at hh
  rw [(h.density_deriv _ _).deriv,(h.density_deriv _ _).deriv,add_sub_cancel_left,
    add_sub_cancel_left]
  exact div_le_div_of_nonneg_right (inv_anti₀ (h.pos _ (h.mem x)) hh) (by norm_num)

theorem Q_eq (h : InverseFront Q V) (hp : frontN p = frontFrom d Q)
    (hy : y ∈ openLevels) : frontQ p y = Q y := by
  have he : frontLevel p = fromLevels Q := by
    funext x
    rw [frontLevel,hp,frontFrom,add_sub_cancel_left]
    ring
  rw [frontQ,he]
  simpa only [h.cancel hy] using Function.leftInverse_invFun h.rev_inc.injective (Q y)

end InverseFront
end PeriodicFronts


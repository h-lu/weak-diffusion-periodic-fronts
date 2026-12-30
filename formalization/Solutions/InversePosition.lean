module
public import Solutions.PlaneCalculus
public import Solutions.FullProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Inverse positions on the full open range of a complete rigid density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε t x y : ℝ} {Y : ℝ → X d} {n : ST}

def openLevels : Set ℝ := Ioo (-1) 1
def levelFn (d : ℝ) (n : ST) (t x : ℝ) := 2 * n t (d+x) - 1
def quantile (d : ℝ) (n : ST) : Positions := fun t => Function.invFun (levelFn d n t)
def crossLevel (d : ℝ) (n : ST) (t : ℝ) := levelFn d n t |d|

theorem levels_open : levels ⊆ openLevels :=
  fun _ hy => ⟨(by norm_num : (-1:ℝ) < 0).trans_le hy.1,hy.2⟩

theorem zero_level : (0:ℝ) ∈ levels := ⟨le_rfl,zero_lt_one⟩

namespace FullProfile

theorem level_smooth (h : FullProfile ε Y n) : ContDiff ℝ ∞ (Function.uncurry (levelFn d n)) :=
  (contDiff_const.mul (h.smooth.comp
    (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)))).sub contDiff_const

theorem level_inc (h : FullProfile ε Y n) (t : ℝ) : StrictMono (levelFn d n t) := by
  intro a b hab
  unfold levelFn
  linarith only [h.inc t (show d+a < d+b by linarith only [hab])]

theorem level_zero (h : FullProfile ε Y n) (t : ℝ) : levelFn d n t 0 = 0 := by
  rw [levelFn,add_zero,h.half]
  norm_num

theorem level_odd (h : FullProfile ε Y n) (t x : ℝ) :
    levelFn d n t (-x) = -levelFn d n t x := by
  rw [levelFn,levelFn,← sub_eq_add_neg,h.symm]
  ring

theorem level_mem (h : FullProfile ε Y n) (t x : ℝ) : levelFn d n t x ∈ openLevels := by
  unfold levelFn
  obtain ⟨h₁,h₂⟩ := h.interior t (d+x)
  constructor <;> linarith

theorem level_image (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ∃ x, levelFn d n t x = y := by
  have hl : 0 < (y+1)/2 := by linarith [hy.1]
  have hr : (y+1)/2 < 1 := by linarith [hy.2]
  obtain ⟨a,ha⟩ := ((h.ends t).1.eventually_lt_const hl).exists
  obtain ⟨b,hb⟩ := ((h.ends t).2.eventually_const_lt hr).exists
  obtain ⟨z,hz⟩ := intermediate_value_univ a b (h.space t).continuous ⟨ha.le,hb.le⟩
  refine ⟨z-d,?_⟩
  rw [levelFn,add_sub_cancel,hz]
  ring

theorem level_quantile (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    levelFn d n t (quantile d n t y) = y := Function.invFun_eq (h.level_image t hy)

theorem quantile_level (h : FullProfile ε Y n) (t x : ℝ) :
    quantile d n t (levelFn d n t x) = x :=
  Function.leftInverse_invFun (h.level_inc t).injective x

theorem quantile_zero (h : FullProfile ε Y n) (t : ℝ) : quantile d n t 0 = 0 := by
  simpa only [h.level_zero] using h.quantile_level t 0

theorem quantile_odd (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    quantile d n t (-y) = -quantile d n t y := by
  have hh := h.quantile_level t (-quantile d n t y)
  rwa [h.level_odd,h.level_quantile t hy] at hh

theorem quantile_inc (h : FullProfile ε Y n) (t : ℝ) :
    StrictMonoOn (quantile d n t) openLevels := by
  intro a ha b hb hab
  exact (h.level_inc _).lt_iff_lt.mp (by rwa [h.level_quantile _ ha,h.level_quantile _ hb])

theorem quantile_nn (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ levels) :
    0 ≤ quantile d n t y := by
  have hi := (h.quantile_inc t).monotoneOn (levels_open zero_level) (levels_open hy) hy.1
  rwa [h.quantile_zero] at hi

theorem cross_cont (h : FullProfile ε Y n) : Continuous (crossLevel d n) :=
  h.level_smooth.continuous.comp (continuous_id'.prodMk continuous_const)

theorem cross_mem (h : FullProfile ε Y n) (t : ℝ) : crossLevel d n t ∈ levels := by
  have hh := (h.level_inc t).monotone (abs_nonneg d)
  rw [h.level_zero] at hh
  exact ⟨hh,(h.level_mem _ _).2⟩

theorem level_space (h : FullProfile ε Y n) (t x : ℝ) :
    HasDerivAt (levelFn d n t) (2*deriv (n t) (d+x)) x :=
  ((((h.space t).differentiable (by simp) (d+x)).hasDerivAt.comp_const_add d x).const_mul
    2).sub_const 1

theorem level_time (h : FullProfile ε Y n) (t x : ℝ) :
    HasDerivAt (fun r => levelFn d n r x)
      (2 * (F (electric Y t) * ((1-2*n t (d+x))*deriv (n t) (d+x)) +
        ε * deriv (deriv (n t)) (d+x))) t :=
  ((h.time t (d+x)).const_mul 2).sub_const 1

theorem quantile_smoothAt (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (Function.uncurry (quantile d n)) (t,y) := by
  obtain ⟨x,rfl⟩ := h.level_image t hy
  let G := fun z : ℝ × ℝ => (z.1,quantile d n z.1 z.2)
  have he : Function.LeftInverse G (fun z => (z.1,Function.uncurry (levelFn d n) z)) :=
    fun z => Prod.ext rfl (h.quantile_level z.1 z.2)
  have hd := h.level_smooth.contDiffAt (x := (t,x))
  have hb := (deriv_space_component (hd.differentiableAt (by simp))).unique (h.level_space t x)
  have hi := triangular_inverse_smooth hd he (hb.symm ▸ (mul_pos (by norm_num : (0:ℝ) < 2)
    (h.pos _ _)).ne')
  exact hi.snd

theorem quantile_smooth (h : FullProfile ε Y n) :
    ContDiffOn ℝ ∞ (Function.uncurry (quantile d n)) (univ ×ˢ openLevels) :=
  fun p hp => (h.quantile_smoothAt p.1 hp.2).contDiffWithinAt


theorem quantile_space (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (quantile d n t) y :=
  (h.quantile_smoothAt t hy).comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem quantile_time (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (fun s => quantile d n s y) t :=
  (h.quantile_smoothAt t hy).comp t (contDiffAt_id.prodMk contDiffAt_const)

theorem slope_eq (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    Plan.slope (quantile d n) t y = 1 / (2 * deriv (n t) (d + quantile d n t y)) := by
  have hg := ((h.quantile_space t hy).differentiableAt (by simp)).hasDerivAt
  have hd := (h.level_space t (quantile d n t y)).comp y hg
  have hl : levelFn d n t ∘ quantile d n t =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact h.level_quantile t hz
  have he := hd.unique ((hasDerivAt_id' y).congr_of_eventuallyEq hl)
  exact (eq_div_iff (mul_pos (by norm_num : (0:ℝ) < 2) (h.pos _ _)).ne').mpr
    ((mul_comm _ _).trans he)

theorem slope_pos (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    0 < Plan.slope (quantile d n) t y := by
  rw [h.slope_eq t hy]
  exact div_pos one_pos (mul_pos (by norm_num) (h.pos _ _))

theorem pressure_eq (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    inverseSlope (quantile d n) t y = 2 * deriv (n t) (d + quantile d n t y) := by
  rw [inverseSlope,h.slope_eq t hy,one_div,one_div,inv_inv]

theorem slope_mono (h : FullProfile ε Y n) (t : ℝ) :
    MonotoneOn (Plan.slope (quantile d n) t) levels := by
  have hc : ContDiff ℝ 1 (deriv (n t)) :=
    (h.classical.2.2.2.2 _ (mem_univ t)).2.1.deriv'
  have ha : AntitoneOn (deriv (n t)) (Ici d) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuous.continuousOn
      (hc.differentiable one_ne_zero).differentiableOn
    rw [interior_Ici]
    intro z hz
    simpa only [add_sub_cancel] using h.concave t (z-d) (sub_pos.mpr hz)
  intro a ha' b hb hab
  rw [h.slope_eq _ (levels_open ha'),h.slope_eq _ (levels_open hb)]
  apply one_div_le_one_div_of_le (mul_pos (by norm_num) (h.pos _ _))
  exact mul_le_mul_of_nonneg_left (ha (le_add_of_nonneg_right (h.quantile_nn t ha'))
    (le_add_of_nonneg_right (h.quantile_nn t hb)) (add_le_add_right
      ((h.quantile_inc t).monotoneOn (levels_open ha') (levels_open hb) hab) _)) (by norm_num)

end FullProfile
end PeriodicFronts

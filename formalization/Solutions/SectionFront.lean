module
public import Solutions.Nonoscillatory
public import Solutions.SectionFixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Centred profiles and inverse coordinates on the section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

/-- Shape conditions on auxiliary return data. The existence and
compactness theorems for the physical flow impose none of them. -/
structure FrontShapeAt (d : ℝ) (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  slope : Continuous (deriv f)
  pos : ∀ x, 0 < deriv f x
  interior : ∀ x, f x ∈ Ioo (0:ℝ) 1
  reflect : ∀ x, f (d-x) = 1 - f (d+x)
  order : ∀ x y, |x| ≤ y → deriv f (d+y) ≤ deriv f (d+x)

def frontN (p : D d) : ℝ → ℝ := by
  classical
  exact if h : ∃ f, Continuous f ∧ f =ᵐ[volume] density p then h.choose else density p

def frontLevel (p : D d) (x : ℝ) := 2 * frontN p (d+x) - 1
def frontQ (p : D d) : ℝ → ℝ := Function.invFun (frontLevel p)
def frontV (p : D d) (y : ℝ) := 1 / (2 * deriv (frontN p) (d+frontQ p y))
def frontZ (p : D d) := frontLevel p |d|

structure Front (p : D d) : Prop extends FrontShapeAt d (frontN p) where
  version : frontN p =ᵐ[volume] density p

theorem frontN_version (hc : Continuous f) (hv : f =ᵐ[volume] density p) :
    frontN p = f := by
  have h : ∃ g, Continuous g ∧ g =ᵐ[volume] density p := ⟨f,hc,hv⟩
  rw [frontN,dite_eq_left h]
  exact Measure.eq_of_ae_eq (h.choose_spec.2.trans hv.symm) h.choose_spec.1 hc

theorem FrontShapeAt.front (h : FrontShapeAt d f) (hv : f =ᵐ[volume] density p) : Front p := by
  exact ⟨by rwa [frontN_version h.diff.continuous hv],by rwa [frontN_version h.diff.continuous hv]⟩

theorem FrontShapeAt.half (h : FrontShapeAt d f) : f d = 1/2 := by
  have he := h.reflect 0
  rw [sub_zero,add_zero] at he
  linarith

theorem FrontShapeAt.max_slope (h : FrontShapeAt d f) (x : ℝ) :
    |deriv f x| ≤ deriv f d := by
  have hm := h.order 0 |x-d| (by simp)
  rw [abs_of_pos (h.pos x)]
  rw [add_zero] at hm
  rcases le_total d x with hx|hx
  · rwa [abs_of_nonneg (sub_nonneg.mpr hx),add_sub_cancel] at hm
  rw [abs_of_nonpos (sub_nonpos.mpr hx),← sub_eq_add_neg,
    slope_symmetric h.diff h.reflect,add_sub_cancel] at hm
  exact hm

theorem FrontShapeAt.lip (h : FrontShapeAt d f) (x y : ℝ) :
    |f y-f x| ≤ deriv f d * |y-x| :=
  slope_bound (fun x => (h.diff x).hasDerivAt) h.max_slope x y

namespace Front

theorem inc (h : Front p) : StrictMono (frontN p) := strictMono_of_deriv_pos h.pos

theorem ends (h : Front p) :
    Tendsto (frontN p) atBot (𝓝 0) ∧ Tendsto (frontN p) atTop (𝓝 1) :=
  ends_of_density h.version h.lip

theorem level_inc (h : Front p) : StrictMono (frontLevel p) := by
  intro x y hxy
  unfold frontLevel
  linarith only [h.inc (show d+x < d+y by linarith only [hxy])]

theorem level_odd (h : Front p) (x : ℝ) : frontLevel p (-x) = -frontLevel p x := by
  rw [frontLevel,frontLevel,← sub_eq_add_neg,h.reflect]
  ring

theorem level_zero (h : Front p) : frontLevel p 0 = 0 := by
  rw [frontLevel,add_zero,h.half]
  norm_num

theorem level_deriv (h : Front p) (x : ℝ) :
    HasDerivAt (frontLevel p) (2*deriv (frontN p) (d+x)) x :=
  ((((h.diff _).hasDerivAt.comp_const_add d x).const_mul 2).sub_const 1)

theorem level_mem (h : Front p) (x : ℝ) : frontLevel p x ∈ openLevels := by
  unfold frontLevel
  obtain ⟨h₁,h₂⟩ := h.interior (d+x)
  constructor <;> linarith only [h₁,h₂]

theorem level_right (h : Front p) (hx : 0 ≤ x) : frontLevel p x ∈ levels :=
  ⟨h.level_zero.ge.trans (h.level_inc.monotone hx),(h.level_mem _).2⟩

theorem z_mem (h : Front p) : frontZ p ∈ levels := h.level_right (abs_nonneg _)

theorem level_Q (h : Front p) (hy : y ∈ openLevels) :
    frontLevel p (frontQ p y) = y := by
  apply Function.invFun_eq
  obtain ⟨a,ha⟩ := (h.ends.1.eventually_lt_const (show 0 < (y+1)/2 by linarith [hy.1])).exists
  obtain ⟨b,hb⟩ := (h.ends.2.eventually_const_lt (show (y+1)/2 < 1 by linarith [hy.2])).exists
  obtain ⟨z,hz⟩ := intermediate_value_univ a b h.diff.continuous ⟨ha.le,hb.le⟩
  exact ⟨z-d,by rw [frontLevel,add_sub_cancel,hz]; ring⟩

theorem Q_level (h : Front p) (x : ℝ) : frontQ p (frontLevel p x) = x :=
  Function.leftInverse_invFun h.level_inc.injective x

theorem Q_odd (h : Front p) (hy : y ∈ openLevels) : frontQ p (-y) = -frontQ p y := by
  have he := h.Q_level (-frontQ p y)
  rwa [h.level_odd,h.level_Q hy] at he

theorem Q_inc (h : Front p) : StrictMonoOn (frontQ p) openLevels :=
  fun _ hx _ hy hxy => h.level_inc.lt_iff_lt.mp (by rwa [h.level_Q hx,h.level_Q hy])

theorem Q_zero (h : Front p) : frontQ p 0 = 0 := by simpa only [h.level_zero] using h.Q_level 0

theorem Q_nn (h : Front p) (hy : y ∈ levels) : 0 ≤ frontQ p y :=
  h.Q_zero.ge.trans (h.Q_inc.monotoneOn (levels_open zero_level) (levels_open hy) hy.1)

theorem Q_cont (h : Front p) (hy : y ∈ openLevels) : ContinuousAt (frontQ p) y := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · have hu := h.level_inc ha
    rw [h.level_Q hy] at hu
    filter_upwards [isOpen_Ioo.mem_nhds hy,Ioi_mem_nhds hu] with z hz hz'
    exact h.level_inc.lt_iff_lt.mp (by rw [h.level_Q hz]; exact hz')
  have hu := h.level_inc hb
  rw [h.level_Q hy] at hu
  filter_upwards [isOpen_Ioo.mem_nhds hy,Iio_mem_nhds hu] with z hz hz'
  exact h.level_inc.lt_iff_lt.mp (by rw [h.level_Q hz]; exact hz')

theorem Q_deriv (h : Front p) (hy : y ∈ openLevels) :
    HasDerivAt (frontQ p) (frontV p y) y := by
  rw [frontV,one_div]
  apply HasDerivAt.of_local_left_inverse (h.Q_cont hy) (h.level_deriv _)
    (mul_pos (by norm_num) (h.pos _)).ne'
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact h.level_Q hz

theorem V_pos (h : Front p) (y : ℝ) : 0 < frontV p y :=
  div_pos one_pos (mul_pos (by norm_num) (h.pos _))

theorem V_cont (h : Front p) (hy : y ∈ openLevels) : ContinuousAt (frontV p) y :=
  continuousAt_const.div (continuousAt_const.mul
    ((h.slope.continuousAt).comp (continuousAt_const.add (h.Q_cont hy))))
    (mul_pos (by norm_num) (h.pos _)).ne'

theorem V_inc (h : Front p) : MonotoneOn (frontV p) levels := by
  intro u hu v hv huv
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) (h.pos _))
    (mul_le_mul_of_nonneg_left (h.order _ _ (by
      rw [abs_of_nonneg (h.Q_nn hu)]
      exact h.Q_inc.monotoneOn (levels_open hu) (levels_open hv) huv)) (by norm_num))

theorem Q_top (h : Front p) : Tendsto (frontQ p) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [Ioo_mem_nhdsLT (h.level_mem a).2] with z hz
  exact h.level_inc.le_iff_le.mp (by rw [h.level_Q ⟨(h.level_mem a).1.trans hz.1,hz.2⟩]; exact hz.1.le)

end Front
end PeriodicFronts


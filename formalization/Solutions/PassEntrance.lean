module
public import Solutions.PassBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The first hit of the intermediate section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

def sec (x y : ℝ) := 10*(x^2+x*y+y^2)-3

theorem sec_eq (x y : ℝ) : G x-G y = sec x y * (x-y) := by unfold sec G; ring

theorem sec_range (hx : x ∈ Icc (-3) mark) (hy : y ∈ Icc (-3) mark) :
    sec x y ∈ Icc (1:ℝ) 300 := by
  have hu : mark ≤ -(3/8) := by unfold mark; linarith only [unit_range.1]
  have he (x y : ℝ) (hx : x ∈ Icc (-3) mark) (hy : y ∈ Icc (-3) mark) :
      9/64 ≤ x*y ∧ x*y ≤ 9 := by
    have hx₀ := hx.2.trans hu
    have hy₀ := hy.2.trans hu
    constructor
    · nlinarith only [hx₀,hy₀,mul_nonneg (sub_nonneg.mpr hx₀) (sub_nonneg.mpr hy₀)]
    · linarith only [mul_le_mul (neg_le_neg hx.1) (neg_le_neg hy.1)
        (by linarith only [hy₀] : 0 ≤ -y) (by norm_num)]
  have h₁ := he x x hx hx
  have h₂ := he x y hx hy
  have h₃ := he y y hy hy
  unfold sec
  constructor <;> linarith only [h₁.1,h₂.1,h₃.1,h₁.2,h₂.2,h₃.2]

theorem D_range (hx : x ∈ Icc (-3) mark) : D x ∈ Icc (1:ℝ) 300 := by
  rw [show D x = sec x x by unfold D sec; ring]
  exact sec_range hx hx

namespace Run
variable (r' : Run m η U)
include r'

theorem cx : Continuous U.x :=
  continuous_iff_continuousAt.mpr fun t => (r'.dx t).continuousAt

theorem cz : Continuous U.z :=
  continuous_iff_continuousAt.mpr fun t => (r'.dz t).continuousAt

theorem dh (t : ℝ) : HasDerivAt U.h (U.v t - D (U.x t) * (U.h t/(5*η))) t :=
  (r'.dz t).sub ((G_deriv _).comp t (r'.dx t))

theorem ch : Continuous U.h :=
  continuous_iff_continuousAt.mpr fun t => (r'.dh t).continuousAt

theorem z_rate (hst : s ≤ t) : |U.z t-U.z s| ≤ 20*(t-s) :=
  abs_rate hst r'.cz.continuousOn fun _ _ => ⟨_,r'.dz _,r'.boundedV _⟩

theorem z_gain (hst : s ≤ t) (hx : ∀ y ∈ Icc s t, U.x y ≤ bridge) :
    m*(t-s) ≤ U.z t-U.z s :=
  rate_min hst r'.cz.continuousOn fun _ hy => ⟨_,r'.dz _,r'.ascend _ (hx _ (Ioo_subset_Icc_self hy))⟩

theorem start_h : U.h U.start ∈ Icc (-2) 0 := by
  rw [Arc.h,r'.beginX,G_edge]
  constructor <;> linarith only [unit_range.1,unit_range.2,r'.beginZ.1,r'.beginZ.2]

end Run

/-- The first arrival at the specified midpoint. -/
structure Incoming (m η : ℝ) (U : Arc) (a : ℝ) : Prop extends Run m η U where
  time : a ∈ Ioo U.start U.stop
  hit : U.x a = mark
  before : ∀ t ∈ Ico U.start a, U.x t < mark
  gap : 0 ≤ U.h a

theorem Run.incoming (r' : Run m η U) : ∃ a, Incoming m η U a := by
  obtain ⟨a,ha,hx,he,hd⟩ := first_up r'.cx.continuousOn r'.order.le
    (r'.beginX.trans_lt edge_mark) (mark_edge.le.trans_eq r'.endX.symm)
  refine ⟨a,r',⟨ha.1,ha.2.lt_of_ne ?_⟩,hx,he,?_⟩
  · rintro rfl
    exact mark_edge.ne (hx.symm.trans r'.endX)
  have hp := hd _ (r'.dx a)
  rwa [le_div_iff₀ (mul_pos (by norm_num) r'.relax),zero_mul] at hp

def Arc.rise (U : Arc) (a : ℝ) := U.z a-U.z U.start
def Arc.phase (U : Arc) (a t : ℝ) := (U.z t-U.z U.start)/U.rise a

namespace Incoming
variable (p' : Incoming m η U a)
include p'

theorem x_range (ht : t ∈ Icc U.start a) : U.x t ∈ Icc (-3) mark := by
  refine ⟨(abs_le.mp (p'.boundedX t)).1,?_⟩
  rcases ht.2.eq_or_lt with rfl|he
  · exact p'.hit.le
  exact (p'.before _ ⟨ht.1,he⟩).le

theorem d_range (ht : t ∈ Icc U.start a) : D (U.x t) ∈ Icc (1:ℝ) 300 :=
  D_range (p'.x_range ht)

theorem speed (ht : t ∈ Icc U.start a) : m ≤ U.v t :=
  p'.ascend t ((p'.x_range ht).2.trans mark_bridge.le)

theorem rise : U.rise a ∈ Icc (1:ℝ) 40 := by
  have hh := p'.gap
  rw [Arc.h,p'.hit,G_mark] at hh
  unfold Arc.rise
  constructor
  · linarith only [hh,p'.beginZ.2,unit_range.1]
  linarith only [p'.beginZ.1,(abs_le.mp (p'.boundedZ a)).2]

theorem duration : 1/20 ≤ a-U.start := by
  have h₁ := p'.rise.1
  unfold Arc.rise at h₁
  linarith only [h₁,(abs_le.mp (p'.z_rate p'.time.1.le)).2]

end Incoming

end Passage

end PeriodicFronts

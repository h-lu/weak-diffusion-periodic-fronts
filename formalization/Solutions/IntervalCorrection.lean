module
public import Solutions.PositionBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The smooth correction between two low arrivals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace PositionBarrier
variable {L u : ℝ} (w : PositionBarrier d L)

def H (x y : ℝ) := y/(w.g y + x)

def H₁ (x y : ℝ) := 1/(w.g y+x) - y^2*w.k y/(w.g y+x)^2

def H₂ (x y : ℝ) :=
  -(3*w.k y+y^2*w.k₁ y)/(w.g y+x)^2 + 2*y^2*(w.k y)^2/(w.g y+x)^3

def J (u x y : ℝ) := w.a*y*(x/(w.g y+x)-x/(w.g y+u))

def J₁ (u x y : ℝ) := w.a*x*(w.H₁ x y-w.H₁ u y)

def J₂ (u x y : ℝ) := w.a*x*(w.H₂ x y-w.H₂ u y)

def Jt (u x y : ℝ) := w.a*y*(w.g y/(w.g y+x)^2-1/(w.g y+u))

theorem H_deriv (hx : 0 ≤ x) (y : ℝ) : HasDerivAt (w.H x) (w.H₁ x y) y := by
  have hp := add_pos_of_pos_of_nonneg (w.g_pos y) hx
  refine ((hasDerivAt_id' y).fun_div ((w.g_deriv y).add_const x) hp.ne').congr_deriv ?_
  unfold H₁
  field_simp

theorem H₁_deriv (hx : 0 ≤ x) (y : ℝ) : HasDerivAt (w.H₁ x) (y*w.H₂ x y) y := by
  have hp := add_pos_of_pos_of_nonneg (w.g_pos y) hx
  have hv := (w.g_deriv y).add_const x
  refine (((hasDerivAt_const y (1:ℝ)).fun_div hv hp.ne').fun_sub
    ((((hasDerivAt_id' y).fun_pow 2).fun_mul (w.k_deriv y)).fun_div
      (hv.fun_pow 2) (pow_ne_zero _ hp.ne'))).congr_deriv ?_
  unfold H₂
  field_simp
  ring

theorem J_deriv (hu : 0 ≤ u) (hx : 0 ≤ x) (y : ℝ) :
    HasDerivAt (w.J u x) (w.J₁ u x y) y := by
  refine (((w.H_deriv hx y).fun_sub (w.H_deriv hu y)).const_mul (w.a*x)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => by unfold H J; ring

theorem J₁_deriv (hu : 0 ≤ u) (hx : 0 ≤ x) (y : ℝ) :
    HasDerivAt (w.J₁ u x) (y*w.J₂ u x y) y := by
  refine (((w.H₁_deriv hx y).fun_sub (w.H₁_deriv hu y)).const_mul (w.a*x)).congr_deriv ?_
  unfold J₂
  ring

theorem J_time (u : ℝ) (hx : 0 ≤ x) (y : ℝ) :
    HasDerivAt (fun t => w.J u t y) (w.Jt u x y) x := by
  have hp := add_pos_of_pos_of_nonneg (w.g_pos y) hx
  have h := hasDerivAt_id' x
  refine (((h.fun_div (h.const_add (w.g y)) hp.ne').fun_sub (h.div_const
    (w.g y+u))).const_mul (w.a*y)).congr_deriv ?_
  unfold Jt
  ring

theorem J_start (u y : ℝ) : w.J u 0 y = 0 := by simp [J]

theorem J_end (u y : ℝ) : w.J u u y = 0 := by simp [J]

theorem J_nn (hx : x ∈ Icc 0 u) (hy : 0 ≤ y) : 0 ≤ w.J u x y := by
  exact mul_nonneg (mul_nonneg w.posA.le hy) (sub_nonneg.mpr (div_le_div_of_nonneg_left
    hx.1 (add_pos_of_pos_of_nonneg (w.g_pos _) hx.1) (add_le_add_right hx.2 _)))

theorem J_bound (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) : w.J u x y ≤ w.a*y := by
  have hp := w.g_pos y
  exact mul_le_of_le_one_right (mul_nonneg w.posA.le hy)
    ((sub_le_self _ (by positivity : 0 ≤ x/(w.g y+u))).trans
      ((div_le_one (add_pos_of_pos_of_nonneg hp hx)).mpr (le_add_of_nonneg_left hp.le)))


theorem J_cont {α : Type*} [TopologicalSpace α] {s : Set α} {X Y : α → ℝ} (hu : 0 ≤ u)
    (hx : ContinuousOn X s) (hy : ContinuousOn Y s) (hn : ∀ t ∈ s, 0 ≤ X t) :
    ContinuousOn (fun t => w.J u (X t) (Y t)) s := by
  have hg := w.g_cont.comp_continuousOn hy
  exact (continuousOn_const.mul hy).mul ((hx.div (hg.add hx)
    (fun t ht => (add_pos_of_pos_of_nonneg (w.g_pos _) (hn t ht)).ne')).sub
      (hx.div (hg.add continuousOn_const)
        (fun _ _ => (add_pos_of_pos_of_nonneg (w.g_pos _) hu).ne')))

theorem H_cont {α : Type*} [TopologicalSpace α] {s : Set α} {X Y : α → ℝ}
    (hx : ContinuousOn X s) (hy : ContinuousOn Y s) (hn : ∀ t ∈ s, 0 ≤ X t) :
    ContinuousOn (fun t => w.H₁ (X t) (Y t)) s ∧
    ContinuousOn (fun t => w.H₂ (X t) (Y t)) s := by
  have hg := (w.g_cont.comp_continuousOn hy).add hx
  have hk := w.k_cont.comp_continuousOn hy
  have hk₁ := w.k₁_cont.comp_continuousOn hy
  have hh (t : α) (ht : t ∈ s) : w.g (Y t) + X t ≠ 0 :=
    (add_pos_of_pos_of_nonneg (w.g_pos _) (hn t ht)).ne'
  exact ⟨(continuousOn_const.div hg hh).sub
    (((hy.pow 2).mul hk).div (hg.pow 2) (fun t ht => pow_ne_zero _ (hh t ht))),
    (((continuousOn_const.mul hk).add ((hy.pow 2).mul hk₁)).neg.div (hg.pow 2)
      (fun t ht => pow_ne_zero _ (hh t ht))).add
    (((continuousOn_const.mul (hy.pow 2)).mul (hk.pow 2)).div (hg.pow 3)
      (fun t ht => pow_ne_zero _ (hh t ht)))⟩

theorem J_uniform : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc 0 L, ∀ x ∈ Icc 0 u, ∀ y ∈ levels,
    w.J₁ u x y ≤ C ∧ -C ≤ w.J₂ u x y := by
  let S := Icc 0 L ×ˢ Icc 0 L ×ˢ Icc (0:ℝ) 1
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hx : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) S := continuous_snd.fst.continuousOn
  have hy : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) S := continuous_snd.snd.continuousOn
  have hu : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1) S := continuous_fst.continuousOn
  have h₁ := w.H_cont hx hy (fun _ ht => ht.2.1.1)
  have h₂ := w.H_cont hu hy (fun _ ht => ht.1.1)
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      |w.J₁ p.1 p.2.1 p.2.2| + |w.J₂ p.1 p.2.1 p.2.2|) S :=
    ((continuousOn_const.mul hx).mul (h₁.1.sub h₂.1)).abs.add
      ((continuousOn_const.mul hx).mul (h₁.2.sub h₂.2)).abs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max C 1,lt_max_of_lt_right one_pos,fun u hu x hx y hy => ?_⟩
  have hh := hC (u,x,y) ⟨hu,⟨hx.1,hx.2.trans hu.2⟩,Ico_subset_Icc_self hy⟩
  rw [Real.norm_eq_abs] at hh
  have hi : |w.J₁ u x y| + |w.J₂ u x y| ≤ max C 1 :=
    (le_abs_self _).trans (hh.trans (le_max_left _ _))
  exact ⟨(le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hi),
    (abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hi)).1⟩

end PositionBarrier
end PeriodicFronts

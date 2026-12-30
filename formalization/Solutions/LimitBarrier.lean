module
public import Solutions.LimitTime
public import Solutions.SectionSeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint suppression and contact inequalities for differences of potentials
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

open Green

def below (δ : ℝ) (f g : Shape) (x : ℝ) := f.M x - g.M x - δ/arcWeight x

theorem below_zero (δ : ℝ) (f g : Shape) : below δ f g 0 = -δ := by
  simp [below,Stationary.M_origin,arcWeight,B]

theorem arc_size_limit : Tendsto (fun x => arcWeight x * size x) (𝓝[<] 1) (𝓝 0) := by
  have ht := (size_sq_limit.const_mul 2).sqrt
  rw [mul_zero,sqrt_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    exact mul_nonneg (arcWeight_pos (levels_open hx)).le (size_pos hx).le
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  have he := mul_le_mul_of_nonneg_right (B_upper hx) (sq_nonneg (size x))
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,arcWeight_sq (levels_open hx)]
  linarith only [he]

theorem endpoint {u v : ℝ} (h : Bounds d k M G) (h' : Bounds d u v H)
    (hδ : 0 < δ) :
    ∃ b ∈ levels, ∀ t x, x ∈ levels → b < x →
      below δ (G t) (H t) x ≤ -δ ∧ below δ (H t) (G t) x ≤ -δ := by
  have ht := (arc_size_limit.const_mul (12*(M+v))).add (arc_limit.const_mul δ)
  rw [mul_zero,mul_zero,zero_add] at ht
  obtain ⟨l,hl,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (ht.eventually_lt_const hδ)
  refine ⟨max 0 l,⟨le_max_left _ _,max_lt zero_lt_one hl⟩,?_⟩
  intro t x hx hb
  have hp := arcWeight_pos (levels_open hx)
  have ha : 12*(M+v)*(arcWeight x*size x)+δ*arcWeight x < δ :=
    he (show x ∈ Ioo l 1 from ⟨(le_max_right _ _).trans_lt hb,hx.2⟩)
  have hm := mul_le_mul_of_nonneg_right
    ((abs_sub ((G t).M x) ((H t).M x)).trans
      (add_le_add (h.growth t x hx) (h'.growth t x hx))) hp.le
  have hs : |(G t).M x - (H t).M x| - δ/arcWeight x ≤ -δ := by
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [ha,hm]
  constructor
  · exact (sub_le_sub (le_abs_self _) le_rfl).trans hs
  unfold below
  rw [abs_sub_comm] at hs
  exact (sub_le_sub (le_abs_self _) le_rfl).trans hs

theorem below_cont {u v : ℝ} (h : Bounds d k M G) (h' : Bounds d u v H)
    (hw : Speed w) (ha : Averaged w G) (ha' : Averaged w H) (δ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => below δ (G p.1) (H p.1) p.2) (univ ×ˢ levels) :=
  ((h.continuous hw ha).sub (h'.continuous hw ha')).sub
    (continuousOn_const.div (arcWeight_cont.comp continuous_snd).continuousOn
      (fun _ hx => (arcWeight_pos (levels_open hx.2)).ne'))

theorem below_time (ha : Averaged w G) (ha' : Averaged w H) (δ t : ℝ) (hx : x ∈ levels) :
    HasDerivAt (fun z => below δ (G z) (H z) x)
      (2*((G t).mean w x-(G t).mean w 0) - 2*((H t).mean w x-(H t).mean w 0)) t :=
  ((((ha t).2.2 x hx).2).fun_sub ((ha' t).2.2 x hx).2).sub_const _

end Entire

end PeriodicFronts

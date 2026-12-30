module
public import Solutions.PastTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single exponential envelope after correcting each past period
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

namespace Batch
variable {B : Batch d}

theorem negative_gap (hr : r ≤ 0) (ν : ℝ) (p q : X d) :
    gapAt ν r p q ≤ exp (-r)*dist p q := by
  rw [dist_as_sum,gapAt,mul_add]
  refine add_le_add le_rfl ?_
  rw [bulk,← integral_const_mul]
  refine integral_mono (bulk_int _ _ _ _) ((density_gap _ _).const_mul _) (fun z => ?_)
  exact mul_le_mul_of_nonneg_right
    ((cut_lt _ _ _).le.trans (Real.one_le_exp (neg_nonneg.mpr hr))) (abs_nonneg _)

theorem Legal.all_tight (h : B.Legal ν T M U Φ) (hi : j ≤ i) (r : ℝ) :
    gapAt ν r ((B.chain i).state j) (Φ ((B.chain i).phase j)) ≤
      M*(B.width i+exp (-r))*B.amp i := by
  rcases le_total 0 r with hr|hr
  · exact (h.laws i).tight j hi r hr
  have hm := h.cost
  have ha := h.pos i
  have hw : 0 < B.width i := ha.trans_le (h.laws i).small
  refine (negative_gap hr _ _ _).trans ((mul_le_mul_of_nonneg_left
    ((h.laws i).close j hi) (exp_pos _).le).trans ?_)
  change exp (-r)*(M*B.amp i) ≤ _
  rw [mul_add,add_mul,mul_comm M (exp _),mul_assoc (exp _)]
  exact le_add_of_nonneg_left (by positivity)

variable {hε : 0 < ε} {hη : 0 < η}

def budget (M V : ℝ) := M*(exp V+V)

theorem Legal.envelope (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (ht : j*T+t ∈ Icc 0 T) :
    ∀ᶠ i in horizon, ∀ r : ℝ,
      gapAt ν r ((B.family T hε hη).Y i t)
        (Φ (B.phase i + t + B.amp i * B.shift T j i)) ≤
        (M * B.width i + budget M V * exp (-r))*B.amp i := by
  have hv := hf.constant
  filter_upwards [h.local j hf.radius] with i hi
  intro r
  rw [← h.rephase,h.restart hf.span hi.1 ht.1]
  refine (hf.part _ _ hi.2 _ ht r).trans ((add_le_add (h.all_tight hi.1 _)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((h.laws i).close j hi.1) hv.le) (exp_pos _).le)).trans ?_)
  rw [neg_sub,sub_eq_add_neg,exp_add,budget]
  unfold amp
  exact le_of_eq (by ring)

theorem Legal.close_aligned (h : B.Legal ν T M (evolveX hε hη) Φ)
    (hf : Flight ν T κ V δ (evolveX hε hη) Φ) (ht : j*T+t ∈ Icc 0 T) :
    ∀ᶠ i in horizon,
      dist ((B.family T hε hη).Y i t) (Φ (B.phase i + t + B.amp i * B.shift T j i)) ≤
        V*M*B.amp i := by
  filter_upwards [h.local j hf.radius] with i hi
  rw [← h.rephase,h.restart hf.span hi.1 ht.1,mul_assoc]
  exact (hf.localDist _ _ hi.2 _ ht).trans (mul_le_mul_of_nonneg_left
    ((h.laws i).close j hi.1) hf.constant.le)

end Batch

end PastFlow

end Attract

end PeriodicFronts

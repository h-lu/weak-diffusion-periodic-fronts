module
public import Solutions.TransportInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of the physical bounded integral with moving radius and states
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

theorem bulk_triangle (ν r : ℝ) (p q w : X d) :
    bulk ν r p w ≤ bulk ν r p q + bulk ν r q w := by
  unfold bulk
  rw [← integral_add (bulk_int _ _ _ _) (bulk_int _ _ _ _)]
  refine integral_mono (bulk_int _ _ _ _) ((bulk_int _ _ _ _).add (bulk_int _ _ _ _)) ?_
  intro z
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (cut_pos _ _ _).le

theorem bulk_le (ν r : ℝ) (p q : X d) : bulk ν r p q ≤ dist p q := by
  rw [dist_as_sum]
  refine le_add_of_nonneg_of_le (hDist_nonneg _ _) (integral_mono (bulk_int _ _ _ _)
    (density_gap _ _) ?_)
  exact fun z => mul_le_of_le_one_left (abs_nonneg _) (cut_lt _ _ _).le

theorem bulk_move (ν r : ℝ) (p q w v : X d) :
    dist (bulk ν r p q) (bulk ν r w v) ≤ dist p w + dist q v := by
  have he (p q w v : X d) :
      bulk ν r p q ≤ dist p w + (bulk ν r w v + dist v q) :=
    (bulk_triangle ν r p w q).trans (add_le_add (bulk_le _ _ _ _)
      ((bulk_triangle ν r w v q).trans (add_le_add le_rfl (bulk_le _ _ _ _))))
  have ha := he p q w v
  have hb := he w v p q
  rw [dist_comm v q] at ha
  rw [dist_comm w p] at hb
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [ha,hb]

theorem bulk_radius (ν : ℝ) (p q : X d) : Continuous (fun r => bulk ν r p q) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun u z => cut ν u (z-d) * |deltaN p q z|)
    (f := fun z => cut ν r (z-d) * |deltaN p q z|)
    (fun z => |deltaN p q z|) (Eventually.of_forall fun _ => (bulk_int _ _ _ _).1)
    _ (density_gap p q)
  · exact Eventually.of_forall fun z =>
      (((continuous_const.div (continuous_exp.add continuous_const)
        (fun _ => (add_pos (exp_pos _) (spread_pos ν (z-d))).ne')).mul
          continuous_const).tendsto r)
  exact Eventually.of_forall fun u => Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cut_pos _ _ _).le (abs_nonneg _))]
    exact mul_le_of_le_one_left (abs_nonneg _) (cut_lt _ _ _).le

theorem bulk_tendsto {ι : Type*} {l : Filter ι} [IsCountablyGenerated l]
    {P Q : ι → X d} {R : ι → ℝ} (hp : Tendsto P l (𝓝 p)) (hq : Tendsto Q l (𝓝 q))
    (hr : Tendsto R l (𝓝 r)) (ν : ℝ) :
    Tendsto (fun i => bulk ν (R i) (P i) (Q i)) l (𝓝 (bulk ν r p q)) := by
  have hh := ((hp.dist (tendsto_const_nhds (x := p))).add
    (hq.dist (tendsto_const_nhds (x := q)))).add
      ((((bulk_radius ν p q).tendsto r).comp hr).dist
        (tendsto_const_nhds (x := bulk ν r p q)))
  rw [dist_self,dist_self,dist_self,add_zero,add_zero] at hh
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun i => dist_nonneg) (fun i => ?_) hh)
  exact (dist_triangle _ (bulk ν (R i) p q) _).trans
    (add_le_add (bulk_move _ _ _ _ _ _) le_rfl)

end Attract

end PeriodicFronts

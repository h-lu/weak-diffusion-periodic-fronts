module
public import Solutions.ShapePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The potential of every physical inverse witness and its time equation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {Q : Positions} {z : ℝ → ℝ}

namespace Plan.InverseFlow

theorem centered_smooth (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n) (t : ℝ) :
    ContDiffOn ℝ ∞ (centered Q t) openLevels := by
  have hs : ContDiffOn ℝ ∞ (Plan.slope (quantile d n) t) openLevels :=
    fun _ hy => (hn.slope_smooth t hy).contDiffWithinAt
  refine (hs.sub (contDiffOn_const (c := shift Q t))).congr fun y hy => ?_
  rw [centered,h.derivative hn t hy,hn.stateV_eq _ hy]

theorem centered_even (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n) (t : ℝ)
    (hy : y ∈ openLevels) : centered Q t (-y) = centered Q t y := by
  have hy' : -y ∈ openLevels := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  rw [centered,centered,h.derivative hn _ hy',h.derivative hn _ hy,hn.stateV_reflect _ hy]

theorem position_formula (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n) (t : ℝ)
    (hy : y ∈ openLevels) : Q t y = shapePosition (centered Q t) (shift Q t) y := by
  refine shapePosition_unique (h.centered_smooth hn t).continuousOn (fun x hx => ?_) ?_ hy
  · rw [centered,sub_add_cancel,h.derivative hn _ hx,hn.stateV_eq _ hx]
    have hd := ((hn.quantile_space t hx).differentiableAt (by simp)).hasDerivAt
    exact hd.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hx)
      fun _ hz => h.position hn _ hz)
  rw [h.position hn _ (levels_open zero_level),hn.quantile_zero]

theorem potential_formula (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n) (t : ℝ)
    (hy : y ∈ levels) : potential (Q t) y = shapePotential (centered Q t) y :=
  potential_cost (h.centered_smooth hn t).continuousOn
    (fun _ hx => h.position_formula hn _ (levels_open hx)) (h.2.2 t).1.1 rfl hy

theorem potential_even (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n) (t : ℝ)
    (hy : y ∈ openLevels) : potential (Q t) |y| = shapePotential (centered Q t) y := by
  rw [h.potential_formula hn _ ⟨abs_nonneg _,abs_lt.mpr hy⟩]
  exact shapePotential_even (fun _ hz => h.centered_even hn _ hz) hy

theorem cost_formula (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n) (t : ℝ)
    (hy : y ∈ openLevels) : levelCost (Y t) y = shapeCost (centered Q t) (shift Q t) y := by
  have hf := hn.front t
  have hx (v : ℝ) (hv : v ∈ openLevels) :
      frontQ (base (Y t)) v = shapePosition (centered Q t) (shift Q t) v := by
    rw [← stateQ_front,hn.stateQ_eq,← h.position hn _ hv,h.position_formula hn _ hv]
  have hd {v : ℝ} := shapeCost_deriv (y := v) (h.centered_smooth hn t).continuousOn (shift Q t)
  rw [hf.state_cost]
  exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
    (fun _ hv => (hf.cost_deriv hv).differentiableAt.differentiableWithinAt)
    (fun _ hv => (hd hv).differentiableAt.differentiableWithinAt)
    (fun v hv => by rw [(hf.cost_deriv hv).deriv,(hd hv).deriv,hx _ hv]) (levels_open zero_level)
    (by rw [hf.cost_zero,shapeCost_zero,h.radius hn, hf.radius_eq]) hy

theorem potential_identity (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (t : ℝ) (hy : y ∈ levels) :
    potential (Q t) y = levelCost (Y t) y / B y - stateR (Y t) := by
  rw [h.potential_formula hn _ hy,h.cost_formula hn _ (levels_open hy),
    shapeCost_eq _ _ (levels_open hy),h.radius hn,mul_div_cancel_left₀ _ (B_pos (levels_open hy)).ne',
    add_sub_cancel_right]

theorem potential_time (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (hc : ClassicalOn ε η univ Y) (hε : 0 < ε) (hη : 0 < η) (t : ℝ) (hy : y ∈ levels) :
    HasDerivAt (fun s => potential (Q s) y)
      (2*ε*(pressureRatio (Y t) y - pressureRatio (Y t) 0)) t := by
  have hd := ((hn.cost_deriv hc hε hη t (levels_open hy)).div_const (B y)).fun_sub
    (hn.radius_deriv hc hε hη t)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s => h.potential_identity hn s hy)
  have hb := B_pos (levels_open hy)
  unfold pressureRatio
  rw [show B 0 = 1 by norm_num [B]]
  field_simp
  ring

end Plan.InverseFlow
end PeriodicFronts

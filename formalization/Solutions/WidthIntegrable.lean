module
public import Solutions.WidthMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrability of the two rational costs at the open endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cost_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (m : ℝ) :
    cost a b m y ≤ a^2 := by
  refine le_trans (min_le_left _ _) ?_
  exact pow_le_pow_left₀ (by positivity)
    (div_le_self ha (le_add_of_nonneg_right (mul_nonneg hb hy))) 2

theorem cost_cont (hb : 0 ≤ b) (a m : ℝ) : ContinuousOn (cost a b m) (Ioi 0) := by
  have h₀ : ∀ x ∈ Ioi (0:ℝ), (1+b*x) ≠ 0 := fun x hx =>
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb (le_of_lt hx))).ne'
  exact ((continuousOn_const.div (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id' _))) h₀).pow 2).inf
    ((continuousOn_const.div (continuousOn_id' _)
      (fun _ hx => (show (0:ℝ) < _ from hx).ne')).pow 2)

theorem cost_int (ha : 0 ≤ a) (hb : 0 ≤ b) (m z : ℝ) :
    IntegrableOn (fun y => cost a b m (1-y)) (Ico z 1) := by
  refine bounded_int (C := a^2) ((cost_cont hb a m).comp
    (continuousOn_const.sub (continuousOn_id' _)) (fun _ hy => sub_pos.mpr hy.2)) ?_
  intro y hy
  rw [abs_of_nonneg (nonneg _ _ _ _)]
  exact cost_le ha hb (sub_nonneg.mpr hy.2.le) m

theorem cost_interval (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (m : ℝ) :
    IntervalIntegrable (cost a b m) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  refine (integrableOn_const (C := a^2) measure_Ioc_lt_top.ne).mono'
    (((cost_cont hb a m).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg _ _ _ _)]
  exact cost_le ha hb hy.1.le m

end WidthBound

end PeriodicFronts

module
public import Solutions.JointTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact interior cost of a projection outside the center
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


omit hn in
theorem traffic_int (hp : 0 < p) (hz : z ∈ levels) :
    IntegrableOn (traffic f w p) (Ico 0 z) := by
  apply (transport_int hf hw hp hz).abs.congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact (traffic_eq hf hw hp (short hz hx)).symm

omit hn in
theorem traffic_oriented (hne : project d f w ≠ center d f w)
    (hx : x ∈ Icc 0 (f.z sLow)) :
    let P := project d f w
    traffic f w P x = orientation P (center d f w) * transport f w P x := by
  dsimp only
  rw [traffic,transport,orientation]
  rcases lt_or_gt_of_ne hne with hp|hp
  · rw [ite_eq_right hp.not_gt,abs_of_nonpos
      (sub_nonpos.mpr (CutCost.project_below hf hw hp hx)),neg_one_mul,neg_mul]
  rw [ite_eq_left hp,abs_of_nonneg (sub_nonneg.mpr (CutCost.project_above hf hw hp hx)),one_mul]

theorem traffic_total (hne : project d f w ≠ center d f w) :
    (∫ x in Ico 0 (f.z sLow), traffic f w (project d f w) x) = mismatch d f w := by
  have hp := project_pos hf hw
  rw [setIntegral_congr_fun measurableSet_Ico
    (show EqOn (traffic f w (project d f w))
      (fun x => orientation (project d f w) (center d f w) *
        transport f w (project d f w) x) (Ico 0 (f.z sLow))
      from fun _ hx => traffic_oriented hf hw hne (Ico_subset_Icc_self hx)),
    integral_const_mul,transport_total hf hw hp,mismatch,orientation]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_right h.not_gt,abs_of_nonpos (sub_nonpos.mpr (order_below hn hf hw h).2),
      neg_one_mul,mul_neg]
  rw [ite_eq_left h,abs_of_nonneg (sub_nonneg.mpr (order_above hn hf hw h).2),one_mul]

theorem charge_control (hne : project d f w ≠ center d f w) :
    let P := project d f w
    (∫ x in Ico 0 (f.z sLow), |press f w x-P| * low f x) ≤ mismatch d f w := by
  have hz := hf.level low_band
  have hp := project_pos hf hw
  have hc : ContinuousOn (fun x => |press f w x - project d f w| * low f x) (Icc 0 (f.z sLow)) :=
    (((press_cont hf hw).sub continuousOn_const).abs.mul (low_cont hf)).mono (short_closed hz)
  dsimp only
  rw [← traffic_total hn hf hw hne]
  exact setIntegral_mono_on ((hc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self)
    (traffic_int hf hw hp hz) measurableSet_Ico (fun _ hx =>
      mul_le_mul_of_nonneg_left (charge_bounds hf hw hp (short hz hx)).1 (abs_nonneg _))

end JointMass

end PeriodicFronts

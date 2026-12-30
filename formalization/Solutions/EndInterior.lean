module
public import Solutions.EndDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Estimates of the first and third contributions at large distance
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Distant d f w T)
include h

theorem Distant.first :
    let b := TrialFlow.trial d f w
    |b.first| ≤ 224/T * b.Ni^2 := by
  have ht := h.pos
  have hz := h.valid.level low_band
  have hi := first_int h.valid h.speed
  have hj := (density_int T hz.2.le).mul_const (T^4 * (TrialFlow.trial d f w).Ni^2)
  change |∫ x in Ico 0 (f.z sLow), firstRow d f w x| ≤ _
  apply (abs_integral_le_integral_abs).trans
  apply (setIntegral_mono_on hi.abs hj measurableSet_Ico (fun _ hx => h.row_bound hx)).trans
  rw [integral_mul_const]
  apply (mul_le_mul_of_nonneg_right (density_short h.large hz) (by positivity)).trans_eq
  field_simp

theorem Distant.primitive (hp : 0 < p) (hp' : T^8 ≤ 20*p) :
    let b := TrialFlow.trial d f w
    |b.primitive p 1| ≤ 224/T^5 * b.Ni := by
  have hz := h.valid.level low_band
  have hi := CutCost.end_mem h.near h.valid h.speed hp
  have hc := CutCost.continuous_cut (CutCost.widthEnd d f w p)
    (response_space h.valid h.speed hp)
  have hj := (density_int T le_rfl).mul_const (TrialFlow.trial d f w).Ni
  have hn := TraceCost.Ni_nonneg d f w
  dsimp only
  rw [CutCost.apply_primitive h.valid h.speed hp (right_mem_Icc.mpr hz.2.le),
    CutCost.applyCut,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  apply (abs_integral_le_integral_abs).trans
  refine (setIntegral_mono_on ((hc.integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self).abs hj measurableSet_Ico ?_).trans ?_
  · intro x hx
    have hw := cutWeight_mem hi.1 hx.2.le
    rw [abs_mul,abs_of_nonneg hw.1,← response_eq h.valid h.speed hx hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (h.density_response hp hp' hx)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (density_total h.large) hn

theorem Distant.between (hp : p ∈ uIcc (center d f w) (project d f w)) : T^8 ≤ 20*p := by
  have ha := h.value.symm.trans_le h.toRegime.center_bounds.1
  have hb := h.value.symm.trans_le h.toRegime.project_bounds.1
  rcases le_total (center d f w) (project d f w) with he|he
  · rw [uIcc_of_le he] at hp
    linarith only [ha,hp.1]
  rw [uIcc_comm,uIcc_of_le he] at hp
  linarith only [hb,hp.1]

theorem Distant.third :
    let b := TrialFlow.trial d f w
    |b.third| ≤ 182112/T * b.Ni * b.No := by
  have ht := h.pos
  obtain ⟨p,hp,h₀,he⟩ := CutCost.third_mean h.near h.valid h.speed
  have hh := h.toRegime.mismatch
  rw [h.root] at hh
  dsimp only
  rw [he,abs_mul]
  refine (mul_le_mul hh (h.primitive h₀ (h.between hp)) (abs_nonneg _)
    (mul_nonneg (by positivity) (CutCost.No_nonneg _ _ _))).trans_eq ?_
  field_simp
  <;> ring

end EndGap

end PeriodicFronts

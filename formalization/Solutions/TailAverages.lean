module
public import Solutions.ShapeClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Monotonicity of tail averages on half-open intervals without boundary traces
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary
variable {F : ℝ → ℝ} {a b : ℝ}

def tail (F : ℝ → ℝ) (a : ℝ) := ∫ x in Ico a 1, F x

structure IncreasingTail (F : ℝ → ℝ) : Prop where
  mono : MonotoneOn F levels
  start : F 0 = 0
  integrable : IntegrableOn F levels

namespace IncreasingTail
variable (h : IncreasingTail F)
include h

theorem nonneg (ha : a ∈ levels) : 0 ≤ F a :=
  h.start.ge.trans (h.mono zero_level ha ha.1)

theorem subint (ha : a ∈ levels) : IntegrableOn F (Ico a 1) :=
  h.integrable.mono_set (Ico_subset_Ico_left ha.1)

theorem size (ha : a ∈ levels) : (1-a)*F a ≤ tail F a := by
  have he := setIntegral_mono_on (integrableOn_const (C := F a) measure_Ico_lt_top.ne)
    (h.subint ha) measurableSet_Ico (fun x hx => h.mono ha ⟨ha.1.trans hx.1,hx.2⟩ hx.1)
  rw [setIntegral_const,volume_real_Ico,smul_eq_mul,max_eq_left (sub_nonneg.mpr ha.2.le)] at he
  exact he

theorem decreasing (ha : a ∈ levels) (hab : a ≤ b) : tail F b ≤ tail F a := by
  apply setIntegral_mono_set (h.subint ha) _ (Ico_subset_Ico_left hab).eventuallySubset
  exact (ae_restrict_mem measurableSet_Ico).mono fun _ hx => h.nonneg ⟨ha.1.trans hx.1,hx.2⟩

theorem average (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    (1-b)*tail F a ≤ (1-a)*tail F b := by
  have hi := (h.subint ha).mono_set (Ico_subset_Ico_right hb.2.le)
  have he := setIntegral_mono_on hi (integrableOn_const (C := F b) measure_Ico_lt_top.ne)
    measurableSet_Ico (fun x hx => h.mono ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩ hb hx.2.le)
  rw [setIntegral_const,volume_real_Ico,smul_eq_mul,max_eq_left (sub_nonneg.mpr hab)] at he
  have ht : tail F a = (∫ x in Ico a b, F x) + tail F b := by
    rw [tail,← Ico_union_Ico_eq_Ico hab hb.2.le,setIntegral_union Ico_disjoint_Ico_same
      measurableSet_Ico hi (h.subint hb)]
    rfl
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hb.2.le),
    mul_le_mul_of_nonneg_left (h.size hb) (sub_nonneg.mpr hab)]

theorem positive (ha : a ∈ levels) (hp : ∃ x ∈ levels, 0 < F x) : 0 < tail F a := by
  obtain ⟨x,hx,hp⟩ := hp
  rcases le_total a x with he|he
  · exact (mul_pos (sub_pos.mpr hx.2) hp).trans_le
      ((h.size hx).trans (h.decreasing ha he))
  exact (mul_pos (sub_pos.mpr ha.2) (hp.trans_le (h.mono hx ha he))).trans_le (h.size ha)

end IncreasingTail
end Stationary
end PeriodicFronts

module
public import Solutions.ResidualRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Subdividing a real interval with a moving right endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Residual
open TrialFlow Stationary TraceCost MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D : MeanTrace.Weight} {F : ℝ → ℝ}

def Cell (F : ℝ → ℝ) (z T l r C : ℝ) :=
  (∫ y in Ico 0 z ∩ Ico l r, F y) ≤ C*T

theorem Cell.full (hc : Cell F z T 0 r C) (hz : z ≤ r) :
    (∫ y in Ico 0 z, F y) ≤ C*T := by
  rwa [Cell,inter_eq_left.mpr (Ico_subset_Ico_right hz)] at hc

theorem Cell.relax (hc : Cell F z T l r C) (ht : 0 ≤ T) (h : C ≤ a) :
    Cell F z T l r a := hc.trans (mul_le_mul_of_nonneg_right h ht)

theorem Cell.merge (hf : IntegrableOn F (Ico 0 z)) (hx : x ∈ Icc l r)
    (ha : Cell F z T l x a) (hb : Cell F z T x r b) :
    Cell F z T l r (a+b) := by
  have hd : Disjoint (Ico 0 z ∩ Ico l x) (Ico 0 z ∩ Ico x r) :=
    Disjoint.mono inter_subset_right inter_subset_right Ico_disjoint_Ico_same
  rw [Cell,← Ico_union_Ico_eq_Ico hx.1 hx.2,inter_union_distrib_left,
    setIntegral_union hd (measurableSet_Ico.inter measurableSet_Ico)
      (hf.mono_set inter_subset_left) (hf.mono_set inter_subset_left),add_mul]
  exact add_le_add ha hb

theorem comparison {G : ℝ → ℝ} (hf : IntegrableOn F (Ico 0 z)) (ht : 0 ≤ T)
    (hg : IntegrableOn G (Ico l r)) (hn : ∀ y ∈ Ico l r, 0 ≤ G y)
    (he : ∀ y ∈ Ico 0 z, y ∈ Ico l r → F y ≤ G y*T)
    (hc : (∫ y in Ico l r, G y) ≤ C) :
    Cell F z T l r C := by
  have hi : IntegrableOn (fun y => G y*T) (Ico l r) := hg.mul_const T
  refine (setIntegral_mono_on (hf.mono_set inter_subset_left) (hi.mono_set inter_subset_right)
    (measurableSet_Ico.inter measurableSet_Ico) (fun y hy => he y hy.1 hy.2)).trans ?_
  refine (setIntegral_mono_set hi ?_ inter_subset_right.eventuallySubset).trans ?_
  · exact (ae_restrict_mem measurableSet_Ico).mono fun _ hy => mul_nonneg (hn _ hy) ht
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hc ht

theorem rectangle (hf : IntegrableOn F (Ico 0 z)) (ht : 0 ≤ T)
    (hl : l ≤ r) (ha : 0 ≤ a)
    (he : ∀ y ∈ Ico 0 z, y ∈ Ico l r → F y ≤ a*T)
    (hc : (r-l)*a ≤ C) :
    Cell F z T l r C := by
  refine comparison hf ht (integrableOn_const (C := a) measure_Ico_lt_top.ne)
    (fun _ _ => ha) he ?_
  rwa [setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hl),smul_eq_mul]

end Residual

end PeriodicFronts

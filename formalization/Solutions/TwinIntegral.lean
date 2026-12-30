module
public import Solutions.TwinPush
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Fundamental theorem of calculus across the matched cuts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

theorem segment_bound (hl : l ≤ r) (hb : ∀ x ∈ Icc l r, |f x| ≤ M) :
    |∫ x in Icc l r, f x| ≤ M*(r-l) := by
  have hu := norm_setIntegral_le_of_norm_le_const (f := f) (measure_Icc_lt_top (μ := volume))
    (s := Icc l r) (C := M) (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)
  rwa [Real.norm_eq_abs,volume_real_Icc_of_le hl] at hu

def integral (H : Coupling d) (l r x : ℝ) := ∫ t in Icc l r, H.push t x

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem integrable (l r : ℝ) (hc : ∀ t, H.regular t → ContinuousAt f t)
    (hb : ∀ t ∈ Icc l r, |f t| ≤ M) : IntegrableOn f (Icc l r) := by
  obtain ⟨cuts,hs⟩ := h₀.cuts l r
  have ht : ContinuousOn f (Mix.times l r cuts) :=
    fun _ h => (hc _ (hs _ (Ioo_subset_Icc_self h.1) h.2)).continuousWithinAt
  have hm := ht.aestronglyMeasurable (μ := volume) (Mix.times_open l r cuts).measurableSet
  rw [Measure.restrict_congr_set (times_ae l r cuts)] at hm
  refine (integrableOn_const (C := M) (s := Icc l r) (μ := volume)
    measure_Icc_lt_top.ne).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hb _ ht

theorem fundamental (hl : l ≤ r) (hc : ContinuousOn f (Icc l r))
    (hd : ∀ t ∈ Ioo l r, H.regular t → HasDerivAt f (g t) t)
    (hi : IntegrableOn g (Icc l r)) : (∫ t in Icc l r, g t) = f r-f l := by
  obtain ⟨cuts,hs⟩ := h₀.cuts l r
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl]
  refine Mix.propagate (fun b => (∫ t in l..b, g t) = f b-f l) cuts hl (by simp) ?_
  intro a ha b hb hu he hh
  have ht : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
  have hv : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mpr (hi.mono_set ht)
  have hw : IntervalIntegrable g volume l a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (hi.mono_set (Icc_subset_Icc_right ha.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals hw hv,hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le (hc.mono ht) _ hv]
  · ring
  intro t h
  exact hd t ⟨ha.1.trans_lt h.1,h.2.trans_le hb.2⟩ (hs t (ht (Ioo_subset_Icc_self h)) (he t h))

theorem push_int (ha : 0 < H.amp) (l r : ℝ) (hx : x ∈ levels) :
    IntegrableOn (fun t => H.push t x) (Icc l r) :=
  h₀.integrable l r (fun t ht => (h₀.push_cont ht (levels_open hx)).comp
    (x := t) (f := fun s => (s,x)) (continuousAt_id.prodMk continuousAt_const))
    (fun t _ => h₀.push_bound ha t hx)

theorem height_change (ha : 0 < H.amp) (hl : l ≤ r) (hx : x ∈ levels) :
    H.height r x-H.height l x = ε*(H.integral l r x-H.integral l r 0) := by
  have h₁ := h₀.push_int ha l r hx
  have h₂ := h₀.push_int ha l r zero_level
  have hu := h₀.fundamental (g := fun t => ε*(H.push t x-H.push t 0)) hl
    (h₀.height_cont hx).continuousOn (fun t _ ht => h₀.height_time ha ht hx)
      ((h₁.sub h₂).const_mul ε)
  rw [integral_const_mul,integral_sub h₁ h₂] at hu
  exact hu.symm

end Good

end Coupling

end Twin

end PeriodicFronts

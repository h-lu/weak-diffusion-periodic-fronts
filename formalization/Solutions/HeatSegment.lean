module
public import Solutions.Restart

/-!
# Density evolution on a finite interval

The first component of the integral equation is independent of the law
that produces the continuous field. All range and regularity arguments
for this component can be applied to either evolution.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
set_option autoImplicit false
variable {ε η s t T : ℝ} {Q : ℝ → Ambient} {q : Ambient}

def HeatSegment (ε : ℝ) (q : Ambient) (Q : ℝ → Ambient) (T : ℝ) : Prop :=
  ContinuousOn Q (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, (Q t).fst - refExcess = freeL ε t q + sourceL ε t Q

theorem OnSegment.heat (h : OnSegment ε η q Q T) : HeatSegment ε q Q T :=
  ⟨h.1, fun _ ht => h.free_density ht⟩

theorem HeatSegment.mono (h : HeatSegment ε q Q T) (ht : t ≤ T) :
    HeatSegment ε q Q t :=
  ⟨h.1.mono (Icc_subset_Icc_right ht), fun _ hr => h.2 _ (Icc_subset_Icc_right ht hr)⟩

theorem HeatSegment.free_density (h : HeatSegment ε q Q T) (hs : s ∈ Icc 0 T) :
    (Q s).fst - refExcess = freeL ε s q + sourceL ε s Q := h.2 s hs

theorem HeatSegment.zero (h : HeatSegment ε q Q T) (hT : 0 ≤ T) :
    (Q 0).fst = q.fst := by
  simpa [freeL, sourceL] using h.2 0 (left_mem_Icc.mpr hT)

theorem HeatSegment.law (h : HeatSegment ε q Q T) (ht : t ∈ Ioc 0 T) :
    (Q t).fst - refExcess = initialL ε t q + sourceL ε t Q := by
  simpa only [freeL, ite_eq_right ht.1.ne'] using h.2 t (Ioc_subset_Icc_self ht)

theorem HeatSegment.mass (h : HeatSegment ε q Q T) (hε : 0 < ε) (ht : t ∈ Icc 0 T) :
    (∫ x, (Q t).fst x) = ∫ x, q.fst x := by
  rcases ht.1.eq_or_lt with h₀|h₀
  · rw [← h₀, h.zero (ht.1.trans ht.2)]
  exact heat_conservation hε h₀ (h.mono ht.2).1 (h.law ⟨h₀, ht.2⟩)

theorem HeatSegment.restart (h : HeatSegment ε q Q T) (hε : 0 < ε)
    (hs : 0 ≤ s) (ht : s+t ≤ T) :
    HeatSegment ε (Q s) (fun r => Q (s+r)) t := by
  refine ⟨h.1.comp (continuousOn_const.add continuousOn_id)
    (fun r hr => ⟨add_nonneg hs hr.1, (add_le_add_right hr.2 _).trans ht⟩), ?_⟩
  intro a ha
  rcases ha.1.eq_or_lt with h₀|h₀
  · simp [← h₀,freeL,sourceL]
  have hu : s+a ∈ Icc 0 T := ⟨add_nonneg hs h₀.le, (add_le_add_right ha.2 _).trans ht⟩
  have hv : s ∈ Icc 0 T := ⟨hs, (le_add_of_nonneg_right h₀.le).trans hu.2⟩
  rw [freeL, ite_eq_right h₀.ne']
  exact restart_density hε hs h₀ (h.mono hu.2).1 (h.2 _ hv)
    (h.law ⟨add_pos_of_nonneg_of_pos hs h₀, hu.2⟩)

end PeriodicFronts

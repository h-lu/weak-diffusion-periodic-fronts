module
public import Solutions.FeedbackUniqueness
public import Solutions.StrictInterior

/-!
# The Cauchy and complete-trajectory compatibility theorem
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η a : ℝ}

theorem evolveX_complete (hε : 0 < ε) (hη : 0 < η)
    {Z : ℝ → X d} (hz : ClassicalOn ε η univ Z) (t : ℝ) (ha : 0 ≤ a) :
    evolveX hε hη (base (Z t)) a = Z (t+a) := by
  obtain ⟨⟨u,hu⟩,he⟩ := hz.translated t
  have hy := evolveN_hasProfile hε hη (base (Z t))
  have hh := hy.unique hu (fun _ hr => evolveD_field_deriv hε hη _ hr) he hε hη
    (by rw [evolveD_zero,add_zero])
  exact base_injective ((evolveX_base_nonneg hε hη _ ha).trans
    (hh (show a ∈ Ici 0 from ha)))

theorem physical_flow (d : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    Flow ε η (evolveX (d := d) hε hη) :=
  ⟨wellPosed d hε hη,interior_flux hε hη,fun _ ht => evolveX_cont_data hε hη ht,
    fun q _ _ ht ha => evolveX_restart hε hη q ht ha,
    fun _ hz t _ ha => evolveX_complete hε hη hz t ha⟩

/-- Existence of the actual physical flow, including the complete-path
clause of the frozen interface. No small parameter condition is needed. -/
theorem cauchy : Plan.CauchyGoal :=
  fun d _ _ hε hη => ⟨_,physical_flow d hε hη⟩

end PeriodicFronts

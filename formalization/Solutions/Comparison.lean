module
public import Solutions.RigidLift
public import Solutions.StrictContraction

/-!
# Scalar comparison for the prescribed field, including the comparison front
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Plan
set_option autoImplicit false

theorem comparison_goal : ComparisonGoal := by
  intro d ε hε E hE
  constructor
  · obtain ⟨r,hr,hf⟩ := smooth_data d (E 0)
    obtain ⟨Y,hY,hy⟩ := prescribed_exists hε hE (base r) hf
    rw [← hy] at hr
    exact ⟨Y,hY,hr,fun _ ht => hY.rigid hε hr ht⟩
  exact fun _ _ hu hv _ _ ha hb => hu.contraction hv hε ha hb

end PeriodicFronts

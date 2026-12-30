module
public import Solutions.ContinuousFlow

/-!
# Global well-posedness of the coupled system on the whole line

The evolution here has the original rough trace, both integral equations,
classical regularity on the open positive strip, strong continuity in the
given relative H² topology, and uniqueness amongst all physical mild paths.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
variable {d ε η t : ℝ}

theorem evolveX_field_deriv (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    HasDerivAt (electric (evolveX hε hη q))
      (feedback (base (evolveX hε hη q t)) / η) t := by
  rw [evolveX_base hε hη q ht]
  refine (evolveD_field_deriv hε hη q ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact congrArg field (evolveX_base hε hη q hs)

theorem evolveX_classical_density (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ClassicalDensity ε (Ioi 0) (evolveX hε hη q) (evolveN hε hη q) := by
  have hu := evolveN_regular hε hη q
  have hA := (amplitude_cont hε hη q).mono Ioi_subset_Ici_self
  refine ⟨hu.zero.cont,hu.one.cont,hu.two.cont,(hu.pdeRate_cont ε hA).congr ?_,?_⟩
  · rintro ⟨t,x⟩ hx
    exact congrArg (fun y => F (field y) * ((1-2*evolveN hε hη q t x)*
      deriv (evolveN hε hη q t) x) + ε * deriv (deriv (evolveN hε hη q t)) x)
      (evolveX_base hε hη q hx.1)
  intro t ht
  have he := evolveN_ends hε hη q ht
  refine ⟨?_,hu.contDiff ht,he.1,he.2,fun x => ⟨evolveN_range hε hη q ht x,?_⟩⟩
  · rw [evolveX_base hε hη q ht]
    exact evolveN_ae hε hη q ht
  dsimp only
  rw [electric, evolveX_base hε hη q ht]
  exact evolveN_time hε hη q ht x

theorem evolveX_classical (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ClassicalOn ε η (Ioi 0) (evolveX hε hη q) := by
  refine ⟨fun _ ht => (evolveX_contAt hε hη q ht).continuousWithinAt,?_,
    fun _ ht => evolveX_field_deriv hε hη q ht,_,evolveX_classical_density hε hη q⟩
  refine (evolveD_field_contDiff hε hη q).congr ?_
  intro t ht
  rw [(evolveX_field_deriv hε hη q ht).deriv, (evolveD_field_deriv hε hη q ht).deriv,
    evolveX_base hε hη q ht]

theorem evolveX_solves (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    Solves ε η q (evolveX hε hη q) := by
  refine ⟨evolveX_mild hε hη q,evolveX_classical hε hη q,?_⟩
  rintro x rfl
  exact ⟨evolveX_zero hε hη x,evolveX_cont hε hη x⟩

/-- The well-posedness clause common to both principal theorems holds
on the entire positive quadrant of parameters. -/
theorem wellPosed (d : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    WellPosed ε η (evolveX (d := d) hε hη) :=
  fun q => ⟨evolveX_solves hε hη q,fun _ hm => mild_unique hε hη hm (evolveX_mild hε hη q)⟩

theorem wellPosed_unique {U : Evolution d} (hU : WellPosed ε η U)
    (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    U q t = evolveX hε hη q t := by
  apply base_injective
  have he := (hU q).2 _ (evolveD_mild hε hη q) (show t ∈ Ici 0 from ht.le)
  rw [fromTrace,ite_eq_right ht.ne'] at he
  exact he.symm.trans (evolveX_base hε hη q ht).symm

end PeriodicFronts

module
public import Solutions.PhysicalFlux
public import ProofInterfaces.Evolution
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The period and the two independent minimizations over phase

The phase variable ranges over all real times. Compactness follows from
periodicity and continuity in the given X metric. A small positive period
is excluded using nonconstancy, without assuming a transversal section.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
variable {d ε η T : ℝ} {Φ Ψ : ℝ → X d}

theorem RegularPeriodic.continuous (h : RegularPeriodic ε η Φ) : Continuous Φ :=
  continuousOn_univ.mp h.1.1

theorem RegularPeriodic.compact (h : RegularPeriodic ε η Φ) : IsCompact (range Φ) := by
  obtain ⟨T,hT,hp⟩ := h.2
  exact hp.compact_of_continuous hT.ne' h.continuous

theorem Orbit.leastPeriod (h : Orbit ε η Φ) : ∃ T : ℝ, LeastPeriod Φ T := by
  obtain ⟨a,b,hab⟩ := h.2
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    ((h.1.continuous.tendsto a).eventually (isOpen_ne.mem_nhds hab))
  have hl : ∀ u : ℝ, 0 < u → Function.Periodic Φ u → δ ≤ u := by
    intro u hu hp
    by_contra! hd'
    obtain ⟨x,hx,he⟩ := hp.exists_mem_Ico hu b a
    apply hd (y := x) _ he.symm
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  let S := Ici δ ∩ ⋂ x : ℝ, {t : ℝ | Φ (x+t) = Φ x}
  have hs : IsClosed S := isClosed_Ici.inter (isClosed_iInter fun x =>
    isClosed_eq (h.1.continuous.comp (continuous_const.add continuous_id')) continuous_const)
  have hi : ∀ u, 0 < u → Function.Periodic Φ u → u ∈ S :=
    fun u hu hp => ⟨hl u hu hp,mem_iInter.mpr fun x => hp x⟩
  obtain ⟨T,hT,hp⟩ := h.1.2
  have hb : BddBelow S := ⟨δ,fun _ hg => hg.1⟩
  have hm := hs.csInf_mem ⟨_,hi _ hT hp⟩ hb
  exact ⟨sInf S,hδ.trans_le hm.1,fun x => mem_iInter.mp hm.2 x,
    fun u hu h => csInf_le hb (hi u hu h)⟩

theorem LeastPeriod.unique {S : ℝ} (h : LeastPeriod Φ T) (h' : LeastPeriod Φ S) :
    T = S := le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem SameOrbit.same_range (h : SameOrbit Φ Ψ) : range Φ = range Ψ := by
  obtain ⟨θ,hθ⟩ := h
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t-θ,by rw [hθ,sub_add_cancel]⟩
  rintro ⟨t,rfl⟩
  exact ⟨t+θ,(hθ _).symm⟩

theorem SameOrbit.same_period (h : SameOrbit Φ Ψ) :
    Function.Periodic Φ T ↔ Function.Periodic Ψ T := by
  obtain ⟨θ,hθ⟩ := h
  constructor
  · intro hp t
    rw [hθ,hθ,add_right_comm,hp]
  intro hp t
  have he := hp (t-θ)
  rwa [hθ,hθ,add_right_comm,sub_add_cancel] at he

theorem SameOrbit.least (h : SameOrbit Φ Ψ) (hp : LeastPeriod Φ T) :
    LeastPeriod Ψ T :=
  ⟨hp.1,h.same_period.mp hp.2.1, fun _ hu he => hp.2.2 _ hu (h.same_period.mpr he)⟩

theorem RegularPeriodic.phase_min (h : RegularPeriodic ε η Φ)
    {f : X d → ℝ} (hc : Continuous f) :
    ∃ θ : ℝ, ∀ s : ℝ, f (Φ θ) ≤ f (Φ s) := by
  obtain ⟨_,⟨θ,rfl⟩,hm⟩ := h.compact.exists_isMinOn (range_nonempty _) hc.continuousOn
  exact ⟨θ,fun s => hm (mem_range_self s)⟩

theorem RegularPeriodic.min_field (h : RegularPeriodic ε η Φ) :
    ∃ θ, ∀ s : ℝ, electric Φ θ ≤ electric Φ s :=
  h.phase_min ((continuous_field d).comp (continuous_base d))

theorem continuous_hDist (x : X d) : Continuous (hDist x) :=
  (continuous_const.dist (continuous_jet d)).add
    (continuous_const.sub ((continuous_field d).comp (continuous_base d))).abs

theorem hDist_le_dist (x y : X d) : hDist x y ≤ dist x y := by
  rw [dist_as_sum]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)

theorem distH_nonneg (x : X d) (Φ : ℝ → X d) : 0 ≤ distH x Φ :=
  le_ciInf fun _ => hDist_nonneg _ _

theorem distZero_nonneg (x : X d) (Φ : ℝ → X d) : 0 ≤ distZero x Φ :=
  le_ciInf fun _ => dist_nonneg

theorem distZero_le (x : X d) (Φ : ℝ → X d) (t : ℝ) : distZero x Φ ≤ dist x (Φ t) :=
  ciInf_le (f := fun s => dist x (Φ s))
    ⟨0,by rintro _ ⟨s,rfl⟩; exact dist_nonneg⟩ t

theorem distH_le (x : X d) (Φ : ℝ → X d) (t : ℝ) : distH x Φ ≤ hDist x (Φ t) :=
  ciInf_le (f := fun s => hDist x (Φ s))
    ⟨0,by rintro _ ⟨s,rfl⟩; exact hDist_nonneg _ _⟩ t

theorem distH_le_distZero (x : X d) (Φ : ℝ → X d) : distH x Φ ≤ distZero x Φ :=
  le_ciInf fun t => (distH_le x Φ t).trans (hDist_le_dist _ _)

theorem RegularPeriodic.min_hDist (h : RegularPeriodic ε η Φ) (x : X d) :
    ∃ θ, hDist x (Φ θ) = distH x Φ := by
  obtain ⟨θ,ht⟩ := h.phase_min (continuous_hDist x)
  exact ⟨θ,le_antisymm (le_ciInf ht) (distH_le _ _ _)⟩

theorem RegularPeriodic.min_dist (h : RegularPeriodic ε η Φ) (x : X d) :
    ∃ θ, dist x (Φ θ) = distZero x Φ := by
  obtain ⟨θ,ht⟩ := h.phase_min ((continuous_const (y := x)).dist continuous_id')
  exact ⟨θ,le_antisymm (le_ciInf ht) (distZero_le _ _ _)⟩

end PeriodicFronts

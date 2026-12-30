module
public import Solutions.ImpulseReach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transversality via the physical slice and a short positive smoothing interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {hε : 0 < ε} {hη : 0 < η} {T s a : ℝ}

theorem RegularAction.curve (h : RegularAction hε hη d) (q : D d)
    (ha : 0 < a) (ht : a < T) :
    ∃ g : ℝ → D d, Tendsto g (𝓝 0) (𝓝 (evolveD hε hη q a)) ∧
      ∃ v, HasDerivAt (fun r => (evolveD hε hη (g r) (T-a)).val) v 0 ∧ crossing v := by
  obtain ⟨F,hd,hf⟩ := h.readout q ha ht
  let L := fderiv ℝ F (lifted hε hη q a)
  have hs : lifted hε hη q a ∈ slice d := ⟨_,lifted_fits hε hη q ha⟩
  obtain ⟨v,⟨f,h₀,hg,hv⟩,hc⟩ := crossing_velocity (convex_slice d) hs L ha ht
    (h.analytic_response q T) (h.terminal q (ha.trans ht))
    (fun _ hi => h.early_response q hi ht F hd hf)
  have he (r : ℝ) : ∃ p : D d, f r ∈ slice d → Fits p (f r) := by
    by_cases hr : f r ∈ slice d
    · obtain ⟨p,hp⟩ := hr
      exact ⟨p,fun _ => hp⟩
    exact ⟨q,fun hm => (hr hm).elim⟩
  choose g hgg using he
  have hfit : ∀ᶠ r in 𝓝 (0:ℝ), Fits (g r) (f r) := hg.mono hgg
  have ho := hv.continuousAt.tendsto
  rw [h₀] at ho
  refine ⟨g,tendsto_subtype_rng.mpr ?_,L v,?_,hc⟩
  · have hp : Tendsto (fun r => (f r).1) (𝓝 0) (𝓝 (lifted hε hη q a).1) :=
      (continuous_fst.tendsto _).comp ho
    rw [lifted_val hε hη q ha] at hp
    exact hp.congr' (hfit.mono fun _ hr => hr.1)
  · have hi : HasFDerivAt F L (f 0) := by rw [h₀]; exact hd.hasFDerivAt
    refine (hi.comp_hasDerivAt 0 hv).congr_of_eventuallyEq ?_
    filter_upwards [ho.eventually hf,hfit] with r hr hr'
    exact (hr _ hr').symm

theorem RegularAction.transverse (h : RegularAction hε hη d) :
    FieldCone.transverse (evolveX (d := d) hε hη) := by
  rintro t ht G hG ⟨x,hx⟩
  have hx' := ((evolveX_cont_zero hε hη x).mono Ioi_subset_Ici_self).tendsto
  rw [evolveX_zero] at hx'
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and
    (hx'.eventually (hG.mem_nhds hx))).exists
  let a := b/2
  have ha : 0 < a := half_pos hb
  have he : a+a = b := add_halves b
  have hT : a < b+t := by linarith only [he,ha,ht]
  obtain ⟨g,hg,v,hv,hc⟩ := h.curve (base x) ha hT
  let y := fun r => evolveX hε hη (g r) a
  have h₁ : evolveX hε hη (evolveD hε hη (base x) a) a ∈ G := by
    rw [← evolveX_base hε hη (base x) ha,evolveX_restart hε hη _ ha ha.le,he]
    exact hb'
  have hy : ∀ᶠ r in 𝓝 (0:ℝ), y r ∈ G :=
    (((evolveX_cont_data hε hη ha).tendsto _).comp hg).eventually (hG.mem_nhds h₁)
  refine pair_of_curve hy ?_ hc
  refine hv.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  dsimp only [atTime,y]
  rw [evolveX_restart hε hη _ ha ht.le,evolveX_base hε hη _ (add_pos ha ht),
    show b+t-a = a+t by linarith only [he]]

end FieldCone
end PeriodicFronts

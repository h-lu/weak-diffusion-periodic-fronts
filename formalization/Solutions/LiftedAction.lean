module
public import Solutions.ContinuousSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Solutions.Operators.AnalyticInverse
public import Solutions.Operators.Superposition

/-!
# Local analytic representations of the true positive-time action
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable (hε : 0 < ε) (hη : 0 < η)

theorem tail_state (q : D d) (ht : 0 < t) :
    ∃ z, Fits (evolveD hε hη q t) z := by
  let f := fun x => evolveN hε hη q t x - ref x
  have hc : Continuous f := ((evolveN_hasProfile hε hη q).profile.space ht).sub ref_cont
  have hv : Tendsto f (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    have hh := evolveN_ends hε hη q ht
    constructor
    · simpa only [sub_self] using hh.1.sub ref_ends.1
    · simpa only [sub_self] using hh.2.sub ref_ends.2
  refine ⟨((evolveD hε hη q t).val,⟨⟨f,hc⟩,hv⟩),rfl,?_⟩
  exact (evolveN_ae hε hη q ht).mono fun x hx => congrArg (· - ref x) hx

/-- Only the values at strictly positive times will be used. -/
def lifted (q : D d) (t : ℝ) : LiftSpace :=
  if ht : 0 < t then (tail_state hε hη q ht).choose else 0

theorem lifted_fits (q : D d) (ht : 0 < t) :
    Fits (evolveD hε hη q t) (lifted hε hη q t) := by
  rw [lifted,dif_pos ht]
  exact (tail_state hε hη q ht).choose_spec

theorem lifted_val (q : D d) (ht : 0 < t) :
    (lifted hε hη q t).1 = (evolveD hε hη q t).val := (lifted_fits hε hη q ht).1

theorem lifted_rep (q : D d) (ht : 0 < t) (x : ℝ) :
    (lifted hε hη q t).2 x = evolveN hε hη q t x - ref x := by
  have hf := (lifted_fits hε hη q ht).2
  have he : (fun z => evolveN hε hη q t z - ref z) =ᵐ[volume]
      (fun z => density (evolveD hε hη q t) z - ref z) :=
    (evolveN_ae hε hη q ht).mono fun z hz => congrArg (· - ref z) hz
  exact congrFun (Measure.eq_of_ae_eq (hf.trans he.symm) (map_continuous _)
    (((evolveN_hasProfile hε hη q).profile.space ht).sub ref_cont)) x

theorem lifted_add {s : ℝ} (q : D d) (hs : 0 ≤ s) (ht : 0 < t) :
    lifted hε hη q (s+t) = lifted hε hη (evolveD hε hη q s) t := by
  have he := lifted_fits hε hη q (add_pos_of_nonneg_of_pos hs ht)
  rw [evolveD_add hε hη _ hs ht.le] at he
  exact he.eq (lifted_fits hε hη _ ht)

/-- A local map on an open ambient neighborhood, agreeing on all compatible
physical data. The value off this slice is used only to take derivatives. -/
def Patch (d : ℝ) (z : LiftSpace) (t : ℝ) : Prop :=
  ∃ F : LiftSpace × ℝ → LiftSpace, AnalyticAt ℝ F (z,t) ∧
    ∀ᶠ p in 𝓝 (z,t), ∀ q : D d, Fits q p.1 → F p = lifted hε hη q p.2

def RegularAction (d : ℝ) : Prop :=
  ∀ q : D d, ∀ z, Fits q z → ∀ t : ℝ, 0 < t → Patch hε hη d z t

variable {hε hη}

theorem RegularAction.trajectory (h : RegularAction hε hη d) (q : D d) (ht : 0 < t) :
    AnalyticAt ℝ (lifted hε hη q) t := by
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hi : s < t := half_lt_self ht
  let z := lifted hε hη q s
  have hz := lifted_fits hε hη q hs
  obtain ⟨F,hF,hf⟩ := h _ _ hz _ (sub_pos.mpr hi)
  have ha : AnalyticAt ℝ (fun r => (z,r-s)) t :=
    analyticAt_const.prod (analyticAt_id.sub analyticAt_const)
  refine (hF.comp_of_eq ha rfl).congr ?_
  filter_upwards [ha.continuousAt.tendsto.eventually hf,lt_mem_nhds hi] with r hr hr'
  change F (z,r-s) = _
  rw [hr _ hz,← lifted_add hε hη q hs.le (sub_pos.mpr hr'),show s+(r-s)=r by ring]

end FieldCone
end PeriodicFronts

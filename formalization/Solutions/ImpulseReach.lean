module
public import Solutions.AnalyticImpulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Forming transverse directions by restarting actual impulse trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {hε : 0 < ε} {hη : 0 < η} {T s a : ℝ}

def insertAt (hε : 0 < ε) (hη : 0 < η) (q : D d) (s r : ℝ) : D d :=
  kick (evolveD hε hη q s) r

theorem RegularAction.inserted (h : RegularAction hε hη d)
    (q : D d) (hs : 0 < s) (ha : s < a) :
    AnalyticAt ℝ (fun r => lifted hε hη (insertAt hε hη q s r) (a-s)) 0 := by
  have hz := lifted_fits hε hη q hs
  let G := fun r : ℝ => (lifted hε hη q s + r • pureLift,a-s)
  have h₁ : AnalyticAt ℝ (fun _ : ℝ => lifted hε hη q s) 0 := analyticAt_const
  have h₂ : AnalyticAt ℝ (fun r : ℝ => r • pureLift) 0 :=
    (show AnalyticAt ℝ (fun r : ℝ => r) 0 from analyticAt_id).smul
      (show AnalyticAt ℝ (fun _ : ℝ => pureLift) 0 from analyticAt_const)
  have hg : AnalyticAt ℝ G 0 :=
    (h₁.add h₂).prod (show AnalyticAt ℝ (fun _ : ℝ => a-s) 0 from analyticAt_const)
  have h₀ : Fits (evolveD hε hη q s) (G 0).1 := by
    simpa only [G,zero_smul,add_zero] using hz
  obtain ⟨F,hF,hf⟩ := h _ _ h₀ _ (sub_pos.mpr ha)
  have hc : AnalyticAt ℝ F (G 0) := hF
  refine (hc.comp hg).congr ?_
  filter_upwards [hg.continuousAt.tendsto.eventually hf] with r hr
  exact hr _ (hz.kick r)

theorem RegularAction.readout (h : RegularAction hε hη d)
    (q : D d) (ha : 0 < a) (ht : a < T) :
    ∃ F : LiftSpace → Ambient, DifferentiableAt ℝ F (lifted hε hη q a) ∧
      ∀ᶠ z in 𝓝 (lifted hε hη q a), ∀ p : D d, Fits p z →
        F z = (evolveD hε hη p (T-a)).val := by
  obtain ⟨F,hF,hf⟩ := h _ _ (lifted_fits hε hη q ha) _ (sub_pos.mpr ht)
  have hi : AnalyticAt ℝ (fun z => (z,T-a)) (lifted hε hη q a) :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun z => (F (z,T-a)).1,
    ((STLC3.analytic_fst _).comp (hF.comp_of_eq hi rfl)).differentiableAt,?_⟩
  filter_upwards [hi.continuousAt.tendsto.eventually hf] with z hz
  intro p hp
  exact (congrArg Prod.fst (hz p hp)).trans (lifted_val hε hη _ (sub_pos.mpr ht))

theorem RegularAction.early_response (h : RegularAction hε hη d)
    (q : D d) (hs : s ∈ Ioo (0:ℝ) a) (ht : a < T)
    (F : LiftSpace → Ambient) (hd : DifferentiableAt ℝ F (lifted hε hη q a))
    (hf : ∀ᶠ z in 𝓝 (lifted hε hη q a), ∀ p : D d, Fits p z →
        F z = (evolveD hε hη p (T-a)).val) :
    ∃ v, velocity (slice d) (lifted hε hη q a) v ∧
      fderiv ℝ F (lifted hε hη q a) v = responseAt hε hη q T s := by
  let g := fun r => lifted hε hη (insertAt hε hη q s r) (a-s)
  have hg : DifferentiableAt ℝ g 0 := (h.inserted q hs.1 hs.2).differentiableAt
  have he : g 0 = lifted hε hη q a := by
    unfold g insertAt
    rw [kick_zero,← lifted_add hε hη q hs.1.le (sub_pos.mpr hs.2),show s+(a-s)=a by ring]
  have hv (r : ℝ) : Fits (evolveD hε hη (insertAt hε hη q s r) (a-s)) (g r) :=
    lifted_fits hε hη _ (sub_pos.mpr hs.2)
  refine ⟨deriv g 0,⟨g,he,Eventually.of_forall fun r => ⟨_,hv r⟩,hg.hasDerivAt⟩,?_⟩
  have h₁ := hd.hasFDerivAt
  rw [← he] at h₁ hf
  have h₂ : HasDerivAt (impulse hε hη q T s) (fderiv ℝ F (g 0) (deriv g 0)) 0 := by
    refine (h₁.comp_hasDerivAt 0 hg.hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.tendsto.eventually hf] with r hr
    rw [Function.comp_apply,hr _ (hv r),← evolveD_add hε hη _
      (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr ht.le),show a-s+(T-a)=T-s by ring]
    rfl
  rw [← he]
  exact h₂.deriv.symm

end FieldCone
end PeriodicFronts

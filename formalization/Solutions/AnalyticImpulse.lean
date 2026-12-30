module
public import Solutions.LiftedAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Analytic dependence of the terminal impulse response on its insertion time
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {hε : 0 < ε} {hη : 0 < η} {T s a : ℝ}

theorem RegularAction.joint_impulse (h : RegularAction hε hη d)
    (q : D d) (hs : s ∈ Ioo (0:ℝ) T) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => impulse hε hη q T p.1 p.2) (s,0) := by
  let g : ℝ × ℝ → LiftSpace × ℝ :=
    fun p => (lifted hε hη q p.1 + p.2 • pureLift,T-p.1)
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => lifted hε hη q p.1) (s,0) :=
    (h.trajectory q hs.1).comp_of_eq (STLC3.analytic_fst (s,(0:ℝ))) rfl
  have h₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2 • pureLift) (s,0) :=
    (STLC3.analytic_snd (s,(0:ℝ))).smul
      (show AnalyticAt ℝ (fun _ : ℝ × ℝ => pureLift) (s,0) from analyticAt_const)
  have hg : AnalyticAt ℝ g (s,0) :=
    (h₁.add h₂).prod (analyticAt_const.sub (STLC3.analytic_fst (s,(0:ℝ))))
  have h₀ : Fits (evolveD hε hη q s) (g (s,0)).1 := by
    simpa only [g,zero_smul,add_zero] using lifted_fits hε hη q hs.1
  obtain ⟨F,hF,hf⟩ := h _ _ h₀ _ (sub_pos.mpr hs.2)
  have he : AnalyticAt ℝ F (g (s,0)) := hF
  refine ((STLC3.analytic_fst _).comp (he.comp hg)).congr ?_
  filter_upwards [hg.continuousAt.tendsto.eventually hf,
    (continuous_fst.tendsto (s,(0:ℝ))).eventually (Ioo_mem_nhds hs.1 hs.2)]
    with p hp hp'
  change (F (g p)).1 = _
  rw [hp _ ((lifted_fits hε hη q hp'.1).kick p.2),
    lifted_val hε hη _ (sub_pos.mpr hp'.2)]
  rfl

theorem RegularAction.analytic_kick (h : RegularAction hε hη d)
    (q : D d) (hs : s ∈ Ioo (0:ℝ) T) :
    AnalyticAt ℝ (impulse hε hη q T s) 0 :=
  (h.joint_impulse q hs).comp (f := fun r => (s,r)) (analyticAt_const.prod analyticAt_id)

theorem RegularAction.analytic_response (h : RegularAction hε hη d)
    (q : D d) (T : ℝ) : AnalyticOnNhd ℝ (responseAt hε hη q T) (Ioo 0 T) := by
  let g := fun p : ℝ × ℝ => impulse hε hη q T p.1 p.2
  intro s hs
  have hc : AnalyticAt ℝ g (s,0) := h.joint_impulse q hs
  have ha : AnalyticAt ℝ (fun z : ℝ => (z,(0:ℝ))) s := analyticAt_id.prod analyticAt_const
  have hh : AnalyticAt ℝ (fun z => fderiv ℝ g (z,0) (0,1)) s :=
    STLC3.analytic_eval (hc.fderiv.comp_of_eq ha rfl) analyticAt_const
  refine hh.congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
  have hd : HasFDerivAt g (fderiv ℝ g (z,0)) (z,0) :=
    (h.joint_impulse q hz).differentiableAt.hasFDerivAt
  have hi : HasDerivAt (fun r => (z,r)) (0,1) (0:ℝ) :=
    (hasDerivAt_const (0:ℝ) z).prodMk (hasDerivAt_id' (0:ℝ))
  exact (hd.comp_hasDerivAt_of_eq 0 hi rfl).deriv.symm

theorem RegularAction.terminal (h : RegularAction hε hη d)
    (q : D d) (ht : 0 < T) : Tendsto (responseAt hε hη q T) (𝓝[<] T) (𝓝 pure) :=
  FieldCone.terminal hε hη ht (fun _ hs => (h.analytic_kick q hs).differentiableAt)

end FieldCone
end PeriodicFronts

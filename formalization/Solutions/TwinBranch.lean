module
public import Solutions.TwinCancel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint convergence of the charge, the sensor and the normalized clock error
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

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

variable {I : Set ℝ} {m : ℝ → ℝ}

theorem Family.Branch.along (hb : A.Branch U I) (hσ : StrictMono σ) :
    (A.along σ).Branch (U ∘ σ) I :=
  fun δ hd => hσ.tendsto_atTop.eventually (hb δ hd)

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem extract_branch (hs : floorS d < sLow) (hm : SelectedBranch m I)
    (hb : A.Branch U I) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ s ∈ band,
      Tendsto (A.sensed U ∘ σ) atTop (𝓝 s) ∧ Tendsto (A.charge U ∘ σ) atTop (𝓝 (m s)) := by
  have hE (i : ℕ) : A.charge U i ∈ Icc (-2) 2 :=
    abs_le.mp (((h₀.good i).frame₁ 0).electric_bound (U i))
  obtain ⟨e,_,σ,hσ,he⟩ := isCompact_Icc.tendsto_subseq hE
  have hi := hm.closed.mem_of_tendsto he
    ((hσ.tendsto_atTop.eventually (hb _ one_pos)).mono fun _ h => h.1)
  have hz : Tendsto (fun i => PeriodicFronts.R (A.charge U i)-A.sensed U i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [hb δ hd] with i h
    rw [Real.dist_eq,sub_zero]
    exact h.2
  have ht : Tendsto (A.sensed U ∘ σ) atTop (𝓝 (PeriodicFronts.R e)) := by
    have hh := ((continuous_R.tendsto _).comp he).sub (hz.comp hσ.tendsto_atTop)
    rw [sub_zero] at hh
    exact hh.congr fun i => sub_sub_cancel _ _
  have hv := ((h₀.primary_legal U).along hσ).band_limit hs (t := U ∘ σ) ht
  refine ⟨σ,hσ,_,hv,ht,?_⟩
  rw [← hm.identifies _ hv _ hi rfl]
  exact he

theorem branch_limit (hs : Station d F) (hh : Trace A T f) (hu : Offset T U C)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (hv : s ∈ band)
    (ht : Tendsto (A.sensed U) atTop (𝓝 s)) (he : Tendsto (A.charge U) atTop (𝓝 (m s)))
    (hz : Tendsto (fun i => (A.H i).nE (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => (A.H i).branchError (clockTest F m x) (response F f x) x (U i))
      atTop (𝓝 0) := by
  have hp := ((clampBand_cont (clockTest_cont hm hs.valid hx)).tendsto s).comp ht
  have hg := ((clampBand_cont (response_cont hs.valid hh.cont hx)).tendsto s).comp ht
  have ha := ((h₀.press_limit hs hv ht hx).const_mul 2).sub
    (hp.mul (h₀.vel₂_limit hs hv ht he hz))
  unfold clockTest at ha
  rw [hm.cancel hs.valid hv (fun s => 2*F.P s x)] at ha
  have hb := small_mul_bounded (v := fun i => (A.H i).nl (U i)) ha
    (Eventually.of_forall fun i => (h₀.good i).nl_bound (h₀.pos i) (U i))
  have hr : Tendsto (fun i => (A.H i).nr (U i)) atTop (𝓝 (-traceValue F f s)) :=
    h₀.radius_limit hs hh hu hv ht
  have hc := (((h₀.coef_limit hs hv ht hx).neg.mul (hr.const_mul (B x))).const_mul 2).sub hg
  have h := (hc.sub ((h₀.nV_limit hs hh hu hv ht he hz).mul hp)).add hb
  rw [cancel_rate hm hs.valid hv,zero_add] at h
  exact h.congr fun i => ((A.H i).split_error _ _ x (U i)).symm

theorem branch_zero (hs : Station d F) (hh : Trace A T f) (hu : Offset T U C)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (hb : A.Branch U I)
    (hz : Tendsto (fun i => (A.H i).nE (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => (A.H i).branchError (clockTest F m x) (response F f x) x (U i))
      atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨σ,hσ,hk⟩ := strictMono_subseq_of_tendsto_atTop hj
  obtain ⟨τ,hτ,s,hv,ht,he⟩ := (h₀.along hk).extract_branch hs.low hm (hb.along hk)
  have ha := hk.comp hτ
  exact ⟨σ ∘ τ,(h₀.along ha).branch_limit hs (hh.along ha) (hu.along ha) hm hx hv ht he
    (hz.comp ha.tendsto_atTop)⟩

end Family.Valid

end Twin

end PeriodicFronts

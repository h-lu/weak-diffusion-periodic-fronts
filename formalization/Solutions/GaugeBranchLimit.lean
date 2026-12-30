module
public import Solutions.GaugeCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Convergence after testing on either branch of the cubic
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}

namespace UniformBatch
variable (h : UniformBatch A W k K L C)
include h

variable {I : Set ℝ} {m : ℝ → ℝ}

theorem extract_branch (hs : floorS d < sLow) (hm : SelectedBranch m I)
    (hb : (diagonal A).Branch U I) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ s ∈ band,
      Tendsto ((diagonal A).sensed U ∘ σ) atTop (𝓝 s) ∧ Tendsto ((diagonal A).charge U ∘ σ) atTop (𝓝 (m s)) := by
  have hE (i : ℕ) : (diagonal A).charge U i ∈ Icc (-2) 2 :=
    abs_le.mp (((h.valid i).frame₁ 0).electric_bound (U i))
  obtain ⟨e,_,σ,hσ,he⟩ := isCompact_Icc.tendsto_subseq hE
  have hi := hm.closed.mem_of_tendsto he
    ((hσ.tendsto_atTop.eventually (hb _ one_pos)).mono fun _ h => h.1)
  have hz : Tendsto (fun i => PeriodicFronts.R ((diagonal A).charge U i)-(diagonal A).sensed U i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [hb δ hd] with i h
    rw [Real.dist_eq,sub_zero]
    exact h.2
  have ht : Tendsto ((diagonal A).sensed U ∘ σ) atTop (𝓝 (PeriodicFronts.R e)) := by
    have hh := ((continuous_R.tendsto _).comp he).sub (hz.comp hσ.tendsto_atTop)
    rw [sub_zero] at hh
    exact hh.congr fun i => sub_sub_cancel _ _
  have hv := ((h.primary U).along hσ).band_limit hs (t := U ∘ σ) ht
  refine ⟨σ,hσ,_,hv,ht,?_⟩
  rw [← hm.identifies _ hv _ hi rfl]
  exact he

theorem branch_limit (hs : Station d F) (hh : Snapshot A U f)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (hv : s ∈ band)
    (ht : Tendsto ((diagonal A).sensed U) atTop (𝓝 s)) (he : Tendsto ((diagonal A).charge U) atTop (𝓝 (m s)))
    (hz : Tendsto (fun i => (A i).variation.e (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => (A i).branchError (clockTest F m x) (turnForcing F f x) x (U i))
      atTop (𝓝 0) := by
  have hp := ((clampBand_cont (clockTest_cont hm hs.valid hx)).tendsto s).comp ht
  have hg := ((clampBand_cont ((hh.slice h).turnForcing_cont hs.valid hx)).tendsto s).comp ht
  have ha := ((h.ratio_limit hs hv ht hx).const_mul 2).sub
    (hp.mul (h.sensor_velocity hs hv ht he))
  unfold clockTest at ha
  rw [hm.cancel hs.valid hv (fun s => 2*F.P s x)] at ha
  have hb := small_mul_bounded (v := fun i => (A i).speed (U i)) ha
    (Eventually.of_forall fun i => (h.est i).rate_le (hh.past i))
  have hr := h.offset_limit hs hv ht hh
  have hq := (h.ratio_limit hs hv ht hx).pow 2
  have hu := hq.mul ((hh.curvature.point (levels_open hx)).const_mul (2*B x))
  have hc := ((((hq.neg.mul (hr.const_mul (B x))).const_mul 2).sub hu).sub hg).sub
    ((h.drift_limit hs hv ht he hh hz).mul hp)
  rw [cancel_forcing hm hs.valid hv] at hc
  have hj := hc.add hb
  rw [zero_add] at hj
  exact hj.congr fun i => ((h.valid i).split_error _ _ hx (U i)).symm

theorem branch_zero (hs : Station d F) (hh : Snapshot A U f)
    (hm : SelectedBranch m I) (hx : x ∈ levels) (hb : (diagonal A).Branch U I)
    (hz : Tendsto (fun i => (A i).variation.e (U i)) atTop (𝓝 0)) :
    Tendsto (fun i => (A i).branchError (clockTest F m x) (turnForcing F f x) x (U i))
      atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨σ,hσ,hk⟩ := strictMono_subseq_of_tendsto_atTop hj
  obtain ⟨τ,hτ,s,hv,ht,he⟩ := (h.along hk).extract_branch hs.low hm (hb.along hk)
  have ha := hk.comp hτ
  exact ⟨σ ∘ τ,(h.along ha).branch_limit hs (hh.along ha) hm hx hv ht he
    (hz.comp ha.tendsto_atTop)⟩

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts

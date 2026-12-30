module
public import Solutions.CoreNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of a real lift from summable increments
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {L C ν decayRate : ℝ} {Φ : ℝ → X d} {θ : ℕ → ℝ}

theorem RegularPeriodic.uniform (h : RegularPeriodic ε η Φ) : UniformContinuous Φ := by
  obtain ⟨T,hT,hp⟩ := h.2
  have hc := (isCompact_Icc (a := (-1 : ℝ)) (b := T+1)).uniformContinuousOn_of_continuous
    h.continuous.continuousOn
  refine Metric.uniformContinuous_iff.mpr fun δ hδ => ?_
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp hc δ hδ
  refine ⟨min 1 r,lt_min one_pos hr,fun a b hab => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hab
  let f := fun s => dist (Φ s) (Φ (s+(b-a)))
  have hf : Function.Periodic f T := by
    intro s
    unfold f
    rw [add_right_comm s T,hp,hp]
  obtain ⟨s,hs,he⟩ := hf.exists_mem_Ico₀ hT a
  unfold f at he
  rw [show a+(b-a) = b by ring] at he
  rw [he]
  rw [dist_comm,Real.dist_eq] at h₁
  obtain ⟨hl,hh⟩ := abs_lt.mp h₁
  apply hu
  · exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  · exact ⟨by linarith only [hs.1,hl],by linarith only [hs.2,hh]⟩
  · rwa [dist_comm,Real.dist_eq,add_sub_cancel_left,← Real.dist_eq,dist_comm]

/-- The integer is used only to locate t inside one segment. -/
def phaseIndex (L t : ℝ) : ℕ := ⌊t/L⌋₊

theorem phaseIndex_mem (hL : 0 < L) (ht : 0 ≤ t) :
    t - (phaseIndex L t:ℝ)*L ∈ Icc (0:ℝ) L := by
  unfold phaseIndex
  have hh := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (t/L))
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg ht hL.le))),
    by linarith only [hh]⟩

def phaseShift (θ : ℕ → ℝ) (L t : ℝ) :=
  θ (phaseIndex L t) - (phaseIndex L t:ℝ)*L

theorem phaseShift_limit (hL : 0 < L) (hν : 0 < ν) (hr : 0 < decayRate)
    (hw : weighted (moment d 1) p q < ⊤)
    (hθ : ∀ j : ℕ, |θ (j+1)-θ j-L| ≤ C*envelope ν decayRate (j*L) p q) :
    ∃ u : ℝ, Tendsto (phaseShift θ L) atTop (𝓝 u) := by
  let f : ℕ → ℝ := fun j => θ j - (j:ℝ)*L
  have hc : CauchySeq f := by
    refine cauchySeq_of_dist_le_of_summable
      (fun j : ℕ => C*envelope ν decayRate (j*L) p q) ?_
      ((envelope_summable hν hr hL p q hw).mul_left C)
    intro j
    rw [dist_comm,Real.dist_eq,show f j.succ - f j = θ (j+1)-θ j-L by
      unfold f; rw [Nat.cast_succ]; ring]
    exact hθ j
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  have hi : Tendsto (phaseIndex L) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hL)
  exact ⟨u,hu.comp hi⟩

theorem phaseShift_converge (h : RegularPeriodic ε η Φ)
    {σ : ℝ → ℝ} {u : ℝ} (hs : Tendsto σ atTop (𝓝 u)) :
    Tendsto (fun t => dist (Φ (t+σ t)) (Φ (t+u))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp h.uniform δ hδ
  filter_upwards [Metric.tendsto_nhds.mp hs r hr] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  apply hu
  rwa [dist_add_left]

end PeriodicFronts

module
public import Solutions.ContinuousLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous extraction for a countable family of Lipschitz sequences
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

open TopologicalSpace
variable {α : Type*} [MetricSpace α] [SeparableSpace α] [Nonempty α]

theorem limit_from_dense {F : ℕ → α → ℝ} {L : ℝ} (hL : 0 < L)
    (hl : ∀ i x y, dist (F i x) (F i y) ≤ L*dist x y)
    (h : ∀ j, CauchySeq (fun i => F i (denseSeq α j))) :
    ∃ g : α → ℝ, ContinuousLimit univ F g := by
  have ha (x : α) : CauchySeq (fun i => F i x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨j,hj⟩ := (denseRange_denseSeq α).exists_dist_lt x
      (show 0 < ε/3/L by positivity)
    have hb : L*dist x (denseSeq α j) < ε/3 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp hj
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h j) (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    let y := denseSeq α j
    have h₁ := (hl m x y).trans_lt hb
    have h₂ := (hl n x y).trans_lt hb
    rw [dist_comm] at h₂
    exact (dist_triangle _ (F m y) _).trans_lt (by
      linarith only [h₁,h₂,hN m hm n hn,dist_triangle (F m y) (F n y) (F n x)])
  choose g hg using fun x => cauchySeq_tendsto_of_complete (ha x)
  refine ⟨g,fun x _ => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have h₁ := Metric.tendsto_nhds.mp (hg x) _ (half_pos he)
  have h₂ := Metric.ball_mem_nhds x (by positivity : 0 < ε/2/L)
  filter_upwards [tendsto_fst.eventually h₁,tendsto_snd.eventually h₂] with p hp hq
  have h₃ := (lt_div_iff₀ hL).mp (Metric.mem_ball.mp hq)
  rw [mul_comm] at h₃
  apply lt_of_le_of_lt (dist_triangle _ (F p.1 x) _)
  change dist (F p.1 p.2) _ + _ < _
  linarith only [hp,(hl p.1 p.2 x).trans_lt h₃]

theorem uniform_diagonal (F : ℕ → ℕ → α → ℝ) (B L : ℕ → ℝ)
    (hL : ∀ n, 0 < L n)
    (hb : ∀ n i x, |F n i x| ≤ B n)
    (hl : ∀ n i x y, dist (F n i x) (F n i y) ≤ L n*dist x y) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ g : ℕ → α → ℝ,
      ∀ n, ContinuousLimit univ (F n ∘ j) (g n) := by
  let A (i : ℕ) (z : ℕ × ℕ) := F z.1 i (denseSeq α z.2)
  have hk : IsCompact {a : ℕ × ℕ → ℝ | ∀ z, a z ∈ Icc (-(B z.1)) (B z.1)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨a,_,j,hj,ha⟩ := hk.tendsto_subseq (x := A)
    (fun i z => abs_le.mp (hb z.1 i _))
  have hd (n r : ℕ) : CauchySeq (fun i => F n (j i) (denseSeq α r)) :=
    (tendsto_pi_nhds.mp ha (n,r)).cauchySeq
  choose g hg using fun n => limit_from_dense (F := F n ∘ j) (hL n)
    (fun i => hl n (j i)) (hd n)
  exact ⟨j,hj,g,hg⟩

end PeriodicFronts

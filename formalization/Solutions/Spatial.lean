module
public import Solutions.StretchedProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform estimates for all witnesses on the complete alternating class
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {W : Window} {k M : ℝ} {Q : Positions} {z : ℝ → ℝ}

theorem Plan.InverseFlow.rescaled_eq (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n) :
    rescaled ε Q = rescaled ε (quantile d n) := by
  ext t x
  rw [rescaled,rescaled,centered,centered,h.derivative hn _ (stretch_mem x),
    hn.stateV_eq _ (stretch_mem x),h.radius hn,hn.stateR_eq]

theorem FullProfile.stretched (hn : FullProfile ε Y n) (h : Invariant ε η K)
    (hc : CompleteIn ε η K Y) (hk : 0 < k) (hr : ∀ p ∈ K, stateR p ≤ M)
    (hw : ∀ p ∈ K, WeightedBounds p k M) :
    ∃ i : Stretched k M, i.u = rescaled ε (quantile d n) := by
  let Q := quantile d n
  have he (t : ℝ) := hw (Y (t/ε)) (hc.2 _).1
  refine ⟨⟨rescaled ε Q,fun t => shift Q (t/ε),fun t => inverseSlope Q (t/ε) 0,
    hn.rescaled_smooth hc.1 h.visc h.relax,fun t => ?_,fun t => ?_,fun t x => ?_,
    hn.rescaled_time hc.1 h.visc h.relax⟩,rfl⟩
  · rw [abs_of_pos (hn.shift_pos _),← hn.stateR_eq]
    exact hr _ (hc.2 _).1
  · have hv := (hn.weighted (he t) (levels_open zero_level)).1
    rw [show B 0 = 1 by norm_num [B],one_mul] at hv
    rw [inverseSlope,abs_of_pos (one_div_pos.mpr (hk.trans_le hv))]
    exact one_div_le_one_div_of_le hk hv
  rw [hn.rescaled_value]
  exact hn.weighted (he t) (stretch_mem x)

theorem stretched_small (d : ℝ) (hs : floorS d < sLow) (W : Window) :
    ∃ k M : ℝ, 0 < k ∧ 0 < M ∧ Small fun ε η => ∀ Y : ℝ → X d,
      Alternating W ε η Y → ∀ Q z, InverseFlow ε Y Q z →
        (∀ t : ℝ, k ≤ B (z t) ∧ ∀ y ∈ levels,
          k ≤ B y * Plan.slope Q t y ∧ B y * Plan.slope Q t y ≤ M) ∧
        ∃ i : Stretched k M, i.u = rescaled ε Q := by
  obtain ⟨k,M,hk,hM,hw⟩ := weighted_small d hs W
  let N := max M (scaleBound d)
  refine ⟨k,N,hk,lt_max_of_lt_left hM,Plan.small_iff.mpr ?_⟩
  filter_upwards [positive_params,hw.ev,(slab_small (hs.trans band_order).le
    (by norm_num : (0:ℝ)<1/2) le_rfl).ev] with p hp he hr Y hy Q z h
  have hK := hy.invariant hp.1 hp.2
  obtain ⟨n,hn⟩ := hy.2.1.fullProfile hp.1 hp.2
  have hh (q : X d) (hq : q ∈ closure (range Y)) : WeightedBounds q k N :=
    ⟨(he _ hy _ hq).1,fun y hl => ⟨((he _ hy _ hq).2 _ hl).1,
      ((he _ hy _ hq).2 _ hl).2.trans (le_max_left _ _)⟩⟩
  refine ⟨fun t => h.bounds hn (hh _ (hy.2.1.2 t).1),?_⟩
  rw [h.rescaled_eq hn]
  exact hn.stretched hK hy.2.1 hk
    (fun q hq => ((hr _ hK).radius _ hq).trans (le_max_right _ _)) hh

theorem spatial_goal : SpatialGoal := by
  intro d hs W
  obtain ⟨k,M,hk,hM,he⟩ := stretched_small d hs W
  obtain ⟨C,hC,hb⟩ := Stretched.estimates hk hM
  refine ⟨k,M,C,hk,hM,hC,he.imp (fun _ _ _ _ hh Y hy Q z h => ?_)⟩
  obtain ⟨hf,i,hi⟩ := hh Y hy Q z h
  exact ⟨hf,hi ▸ hb i⟩

end PeriodicFronts

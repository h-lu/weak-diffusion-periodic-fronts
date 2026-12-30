module
public import Solutions.CentralCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform screening of levels near vacuum
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem Invariant.dry_bound (h : Invariant ε η K) (hr : ∀ q ∈ K, stateR q ≤ scaleBound d)
    (hp : p ∈ K) (hy : y ∈ levels) :
    levelCost p y ≤ 12*scaleBound d*arcWeight y := by
  let C := 11*scaleBound d
  have hf := h.front hp
  have hh := scale_pos d
  have hc : ContinuousOn (costGapAt C (base p)) (Icc 0 1) :=
    (hf.edge_cont.sub (continuous_const.mul B_cont).continuousOn).sub
      (continuous_const.mul arcWeight_cont).continuousOn
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨y,Ico_subset_Icc_self hy⟩ hc
  have hn : costGapAt C (base p) z ≤ 0 := by
    rcases hz.2.eq_or_lt with he|hu
    · simp [he,costGapAt,B,edgeCost,arcWeight]
    rcases hz.1.eq_or_lt with he|hl
    · simp [← he,costGapAt,B,edgeCost,arcWeight,hf.cost_zero]
      unfold C
      positivity
    have hz' : z ∈ openLevels := levels_open ⟨hl.le,hu⟩
    have hm' : IsLocalMax (costGapAt C (base p)) z := hm.isLocalMax (Icc_mem_nhds hl hu)
    have hb := hf.cost_curvature hz' hm'
    have hv := h.weighted_slope_bound hr hp hz'
    rw [stateV_front] at hv
    have h₁ := (div_le_iff₀ (pow_pos (arcWeight_pos hz') 3)).mp
      (show C/(arcWeight z)^3 ≤ 2*frontV (base p) z by linarith only [hb,
        (show 0 ≤ frontR (base p) from hf.tail_nn 0)])
    have h₂ : (arcWeight z)^3 ≤ B z := by
      rw [pow_succ,arcWeight_sq hz']
      exact mul_le_of_le_one_right (B_pos hz').le (arcWeight_le z)
    unfold C at h₁
    linarith only [hv,hh,h₁,mul_le_mul_of_nonneg_left h₂ (hf.V_pos z).le]
  have hw : B y ≤ arcWeight y := by
    rw [← arcWeight_sq (levels_open hy)]
    exact pow_le_of_le_one (arcWeight_pos (levels_open hy)).le (arcWeight_le y) (by decide)
  have he := (hm (Ico_subset_Icc_self hy)).trans hn
  rw [costGapAt,edgeCost_apply _ (levels_open hy),← hf.radius_eq] at he
  rw [hf.state_cost]
  unfold C at he
  linarith only [he,mul_le_mul (hr _ hp) hw (B_pos (levels_open hy)).le hh.le]

def levelCut (d : ℝ) := min (1/2) ((((sLow-floorS d)/2)/(12*scaleBound d))^2)

def innerEdge (d : ℝ) := 1-levelCut d/4

theorem levelCut_pos (hs : floorS d < sLow) : 0 < levelCut d := by
  have := scale_pos d
  have := sub_pos.mpr hs
  unfold levelCut
  positivity

theorem levelCut_half (d : ℝ) : levelCut d ≤ 1/2 := min_le_left _ _

theorem inner_mem (hs : floorS d < sLow) : innerEdge d ∈ Ioo (0:ℝ) 1 := by
  unfold innerEdge
  constructor <;> linarith [levelCut_pos hs,levelCut_half d]

theorem inner_levels (hs : floorS d < sLow) : Icc 0 (innerEdge d) ⊆ levels :=
  fun _ hy => ⟨hy.1,hy.2.trans_lt (inner_mem hs).2⟩

theorem inner_of_cut (hy : y ∈ levels) (h : levelCut d ≤ B y) : y < innerEdge d := by
  have hh : 0 < 1-y := sub_pos.mpr hy.2
  unfold innerEdge
  unfold B at h
  nlinarith only [hh,h,sq_nonneg (1-y)]

theorem Invariant.dry_cut (h : Invariant ε η K) (hr : ∀ q ∈ K, stateR q ≤ scaleBound d)
    (hs : floorS d < sLow) (hp : p ∈ K) (hy : y ∈ levels)
    (hg : (sLow-floorS d)/2 ≤ levelCost p y) : levelCut d ≤ B y := by
  have hv := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<12) (scale_pos d))).mpr
    (show (sLow-floorS d)/2 ≤ arcWeight y*(12*scaleBound d) by
      rw [mul_comm]; exact hg.trans (h.dry_bound hr hp hy))
  unfold levelCut
  apply le_trans (min_le_right _ _)
  rw [← arcWeight_sq (levels_open hy)]
  exact pow_le_pow_left₀ (by have := scale_pos d; have := sub_pos.mpr hs; positivity) hv _

end PeriodicFronts

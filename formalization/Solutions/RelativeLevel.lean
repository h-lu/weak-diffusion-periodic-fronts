module
public import Solutions.CostCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Levels of mass relative to a lower observation threshold
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {ℓ z : ℝ}

def relativeLevel (ℓ : ℝ) (p : X d) (z : ℝ) :=
  (levelCost p z - 2*(1-z)*|d| - (ℓ-floorS d)) / B z

theorem relativeLevel_eq (ℓ : ℝ) (p : X d) (hz : z ∈ openLevels) :
    relativeLevel ℓ p z * B z = levelCost p z - 2*(1-z)*|d| - (ℓ-floorS d) :=
  div_mul_cancel₀ _ (B_pos hz).ne'

theorem Invariant.stateQ_cont (h : Invariant ε η K) :
    ContinuousOn (Function.uncurry stateQ) (K ×ˢ openLevels) := by
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  exact h.stateQ_tendsto hp (by filter_upwards [self_mem_nhdsWithin] with _ hz; exact hz.1)
    continuous_fst.continuousWithinAt hy continuous_snd.continuousWithinAt

theorem Invariant.levelCost_cont (h : Invariant ε η K) :
    ContinuousOn (Function.uncurry levelCost) (K ×ˢ levels) := by
  refine (h.edge_cont.mono (prod_mono Subset.rfl Ico_subset_Icc_self)).congr ?_
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  exact ((h.front hp).state_cost y).trans (edgeCost_apply _ (levels_open hy)).symm

theorem Invariant.relative_cont (h : Invariant ε η K) (ℓ : ℝ) :
    ContinuousOn (Function.uncurry (relativeLevel (d := d) ℓ)) (K ×ˢ levels) :=
  ((h.levelCost_cont.sub
    ((continuous_const.mul (continuous_const.sub continuous_snd)).mul
      continuous_const).continuousOn).sub continuousOn_const).div
    (B_cont.comp continuous_snd).continuousOn (fun _ hz => (B_pos (levels_open hz.2)).ne')

theorem FullProfile.relative_time (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t ℓ : ℝ) (hz : z ∈ openLevels) :
    HasDerivAt (fun s => relativeLevel ℓ (Y s) z)
      (F (electric Y t)+2*ε*pressureRatio (Y t) z) t := by
  refine ((((h.cost_deriv hc hε hη t hz).sub_const (2*(1-z)*|d|)).sub_const
    (ℓ-floorS d)).div_const (B z)).congr_deriv ?_
  have hb := B_pos hz
  unfold pressureRatio
  field_simp

structure InteriorBand (ℓ : ℝ) (K : Set (X d)) : Prop where
  floor : floorS d < sLow
  margin : (sLow-floorS d)/2 ≤ ℓ-floorS d
  sensor : ∀ p ∈ K, stateSensor p ∈ Icc ℓ 4
  radius : ∀ p ∈ K, stateR p ≤ scaleBound d

namespace InteriorBand

theorem threshold (h : InteriorBand ℓ K) : 0 < ℓ := by
  linarith only [floor_nn d,h.margin,h.floor]

theorem sensor_level (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hp : p ∈ K) :
    0 ≤ relativeLevel ℓ p (stateZ p) := by
  rw [relativeLevel,h.sensor_cost_eq hp]
  exact div_nonneg (by linarith only [(hb.sensor _ hp).1])
    (B_pos (levels_open (h.stateZ_mem hp))).le

theorem cut (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hp : p ∈ K)
    (hz : z ∈ levels) (hn : 0 ≤ relativeLevel ℓ p z) : levelCut d ≤ B z := by
  apply h.dry_cut hb.radius hb.floor hp hz
  have he := relativeLevel_eq ℓ p (levels_open hz)
  linarith only [hb.margin,he,mul_nonneg hn (B_pos (levels_open hz)).le,
    mul_nonneg (sub_nonneg.mpr hz.2.le) (abs_nonneg d)]

theorem sensor_cut (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hp : p ∈ K) :
    levelCut d ≤ B (stateZ p) :=
  hb.cut h hp (h.stateZ_mem hp) (hb.sensor_level h hp)

theorem rel_le (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hp : p ∈ K)
    (hz : z ∈ levels) : relativeLevel ℓ p z * levelCut d ≤ stateSensor p - ℓ := by
  rcases le_total (relativeLevel ℓ p z) 0 with hl|hl
  · exact (mul_nonpos_of_nonpos_of_nonneg hl (levelCut_pos hb.floor).le).trans
      (sub_nonneg.mpr (hb.sensor p hp).1)
  apply le_trans (mul_le_mul_of_nonneg_left (hb.cut h hp hz hl) hl)
  rw [relativeLevel_eq _ _ (levels_open hz)]
  linarith only [h.sensor_cost hp (levels_open hz)]

theorem rel_bound (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hp : p ∈ K)
    (hz : z ∈ levels) : relativeLevel ℓ p z ≤ 4/levelCut d := by
  rw [le_div_iff₀ (levelCut_pos hb.floor)]
  linarith only [hb.rel_le h hp hz,hb.threshold,(hb.sensor p hp).2]

theorem rel_max_nn (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hp : p ∈ K)
    (hm : IsMaxOn (relativeLevel ℓ p) (Icc 0 (innerEdge d)) z) :
    0 ≤ relativeLevel ℓ p z := by
  have hz := h.stateZ_mem hp
  exact (hb.sensor_level h hp).trans (hm (show stateZ p ∈ Icc 0 (innerEdge d) from
    ⟨hz.1,(inner_of_cut hz (hb.sensor_cut h hp)).le⟩))

end InteriorBand
end PeriodicFronts

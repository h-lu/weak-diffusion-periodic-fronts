module
public import Solutions.RelativeLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tangency and pressure at the maximizing reference level
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {ℓ z : ℝ}

def referenceCap (d : ℝ) := (1/|d|)/levelCut d

theorem referenceCap_pos (hs : floorS d < sLow) (hd : d ≠ 0) : 0 < referenceCap d :=
  div_pos (one_div_pos.mpr (abs_pos.mpr hd)) (levelCut_pos hs)

namespace InteriorBand

theorem tangent (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hd : d ≠ 0)
    (hp : p ∈ K) (hz : z ∈ Icc 0 (innerEdge d))
    (hm : IsMaxOn (relativeLevel ℓ p) (Icc 0 (innerEdge d)) z) :
    stateQ p z = |d| + z*relativeLevel ℓ p z := by
  let r := relativeLevel ℓ p z
  let f := fun x => levelCost p x - 2*(1-x)*|d| - (ℓ-floorS d) - B x*r
  have hz' := inner_levels hb.floor hz
  have hu := inner_of_cut hz' (hb.cut h hp hz' (hb.rel_max_nn h hp hm))
  have hm' : IsMaxOn f (Icc 0 (innerEdge d)) z := by
    intro x hx
    have h₁ := levels_open (inner_levels hb.floor hx)
    change f x ≤ f z
    unfold f r
    rw [← relativeLevel_eq ℓ p h₁,← relativeLevel_eq ℓ p (levels_open hz')]
    linarith only [mul_le_mul_of_nonneg_right (show relativeLevel ℓ p x ≤
      relativeLevel ℓ p z from hm hx) (B_pos h₁).le]
  have hf : HasDerivAt f (-2*stateQ p z+2*|d|+2*z*relativeLevel ℓ p z) z := by
    refine ((((h.cost_space hp (levels_open hz')).fun_sub
      ((((hasDerivAt_id' z).const_sub 1).const_mul 2).mul_const |d|)).sub_const
        (ℓ-floorS d)).fun_sub ((B_deriv z).mul_const r)).congr_deriv ?_
    unfold r
    ring
  have hl : 0 < z := by
    refine hz.1.lt_of_ne fun he => ?_
    have he' : stateQ p z = 0 := he ▸ h.stateQ_zero hp
    have hn := derivative_negative_right hf.neg (by
      rw [he',← he]
      linarith only [abs_pos.mpr hd])
    obtain ⟨x,hx,hx'⟩ := (hn.and (Ioo_mem_nhdsGT hu)).exists
    exact hx.not_ge (neg_le_neg (hm' (show x ∈ Icc 0 (innerEdge d) from
      ⟨hz.1.trans hx'.1.le,hx'.2.le⟩)))
  linarith only [(hm'.isLocalMax (Icc_mem_nhds hl hu)).hasDerivAt_eq_zero hf]

theorem reference_pressure (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hd : d ≠ 0)
    (hp : p ∈ K) (hz : z ∈ Icc 0 (innerEdge d))
    (hm : IsMaxOn (relativeLevel ℓ p) (Icc 0 (innerEdge d)) z) :
    pressureRatio p z ≤ referenceCap d := by
  have hz' := inner_levels hb.floor hz
  have ho := levels_open hz'
  have hn := hb.rel_max_nn h hp hm
  have he := hb.tangent h hd hp hz hm
  have he' : |d| ≤ |stateQ p z| := by
    apply le_trans _ (le_abs_self _)
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg hz.1 hn)
  have hv : stateP p z ≤ 1/|d| := by
    rw [le_div_iff₀ (abs_pos.mpr hd),mul_comm]
    exact (mul_le_mul_of_nonneg_right he' (h.stateP_pos hp ho).le).trans (h.pressure_tail hp ho)
  exact (div_le_div_of_nonneg_right hv (B_pos ho).le).trans (div_le_div_of_nonneg_left
    (one_div_pos.mpr (abs_pos.mpr hd)).le
    (levelCut_pos hb.floor) (hb.cut h hp hz' hn))

theorem reference_edge (hb : InteriorBand ℓ K) (h : Invariant ε η K) (hd : d ≠ 0)
    (hp : p ∈ K) (hz : z ∈ Icc 0 (innerEdge d))
    (hm : IsMaxOn (relativeLevel ℓ p) (Icc 0 (innerEdge d)) z) :
    |d| + innerEdge d*relativeLevel ℓ p z ≤ stateQ p (innerEdge d) := by
  have hz' := inner_levels hb.floor hz
  have hu := inner_of_cut hz' (hb.cut h hp hz' (hb.rel_max_nn h hp hm))
  have hf := h.front hp
  have he := hb.tangent h hd hp hz hm
  rw [stateQ_front] at he ⊢
  have hv : relativeLevel ℓ p z ≤ frontV (base p) z := by
    by_contra! hh
    linarith only [he,hf.Q_upper hz',mul_le_mul_of_nonneg_right hh.le hz.1,abs_pos.mpr hd]
  have hi : Icc z (innerEdge d) ⊆ levels :=
    (Icc_subset_Icc_left hz.1).trans (inner_levels hb.floor)
  have hr := rate_lower (H := relativeLevel ℓ p z) hu
    (f := frontQ (base p)) (fun _ hx => (hf.Q_cont (levels_open (hi hx))).continuousWithinAt)
    (fun x hx => ⟨_,hf.Q_deriv (levels_open (hi (Ioo_subset_Icc_self hx))),
      hv.trans (hf.V_inc hz' (hi (Ioo_subset_Icc_self hx)) hx.1.le)⟩)
  linarith only [hr,he]

end InteriorBand
end PeriodicFronts

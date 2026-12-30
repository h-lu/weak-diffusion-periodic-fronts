module
public import Solutions.EndpointLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness of physical inverse coordinates and transfer of estimates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {W : Window} {k M : ℝ} {Q : Positions} {z : ℝ → ℝ}

theorem InverseAt.front {u : ℝ → ℝ} (h : InverseAt p u) (hf : Front (base p))
    (hy : y ∈ levels) : u y = stateQ p y := by
  obtain ⟨_,m,hm,hv,_,hu⟩ := h
  have he := Measure.eq_of_ae_eq (hv.trans hf.version.symm) hm hf.diff.continuous
  rw [stateQ_front,← hf.Q_level (u y)]
  apply congrArg
  exact (congrArg (fun f : ℝ → ℝ => 2*f (d+u y)-1) he.symm).trans (hu y hy).2

namespace Plan.InverseFlow

theorem position (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (t : ℝ) (hy : y ∈ openLevels) : Q t y = quantile d n t y := by
  have hh (x : ℝ) (hx : x ∈ levels) : Q t x = quantile d n t x :=
    ((h.2.2 t).1.front (hn.front t) hx).trans (congrFun (hn.stateQ_eq t) x)
  rcases le_total 0 y with hy'|hy'
  · exact hh y ⟨hy',hy.2⟩
  have ha : -y ∈ levels := ⟨neg_nonneg.mpr hy',by linarith only [hy.1]⟩
  have he := (h.2.2 t).2.2.2.2.2.2.2.2.2 (-y) ha
  rw [neg_neg] at he
  rw [he.1,hh _ ha,hn.quantile_odd t hy,neg_neg]

theorem crossing (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (t : ℝ) : z t = stateZ (Y t) := by
  have hc := h.2.2 t
  have hz := levels_open hc.2.2.1
  have he := hc.2.2.2.1
  rw [h.position hn t hz] at he
  rw [hn.stateZ_eq,crossLevel,← he,hn.level_quantile t hz]

theorem derivative (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (t : ℝ) (hy : y ∈ openLevels) : Plan.slope Q t y = stateV (Y t) y := by
  rw [hn.stateV_eq t hy]
  exact Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioo.mem_nhds hy)
    (fun u hu => h.position hn t hu))

theorem radius (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (t : ℝ) : shift Q t = stateR (Y t) := by
  rw [hn.stateR_eq,shift,shift]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ico
    (fun u hu => h.position hn t (levels_open hu)))

theorem bounds (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (hw : WeightedBounds (Y t) k M) :
    k ≤ B (z t) ∧ ∀ y ∈ levels, k ≤ B y * Plan.slope Q t y ∧ B y * Plan.slope Q t y ≤ M := by
  rw [h.crossing hn]
  refine ⟨hw.1,fun y hy => ?_⟩
  rw [h.derivative hn _ (levels_open hy)]
  exact hw.2 y hy

end Plan.InverseFlow

theorem FullProfile.weighted (hn : FullProfile ε Y n) (hw : WeightedBounds (Y t) k M)
    (hy : y ∈ openLevels) :
    B y * Plan.slope (quantile d n) t y ∈ Icc k M := by
  rw [← hn.stateV_eq t hy]
  rcases le_total 0 y with h|h
  · exact hw.2 y ⟨h,hy.2⟩
  have hh := hw.2 (-y) ⟨neg_nonneg.mpr h,by linarith only [hy.1]⟩
  rw [hn.stateV_reflect _ hy,show B (-y) = B y by simp [B]] at hh
  exact hh

theorem weighted_inverse_bounds (d : ℝ) (hs : floorS d < sLow) (W : Window) :
    ∃ k M : ℝ, 0 < k ∧ 0 < M ∧ Small fun ε η => ∀ Y : ℝ → X d,
      Alternating W ε η Y → ∀ Q z, InverseFlow ε Y Q z →
        ∀ t : ℝ, k ≤ B (z t) ∧ ∀ y ∈ levels,
          k ≤ B y * Plan.slope Q t y ∧ B y * Plan.slope Q t y ≤ M := by
  obtain ⟨k,M,hk,hM,hw⟩ := weighted_small d hs W
  refine ⟨k,M,hk,hM,hw.imp (fun _ _ hε hη hh Y ha Q z h t => ?_)⟩
  obtain ⟨n,hn⟩ := ha.2.1.fullProfile hε hη
  exact h.bounds hn (hh Y ha _ (ha.2.1.2 t).1)

end PeriodicFronts

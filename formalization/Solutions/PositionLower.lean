module
public import Solutions.LowChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Propagation from the infinite past and the centre slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace PositionBarrier
variable {W : Window} {v : ℤ → ℝ} {ℓ z a b : ℝ}
  (w : PositionBarrier d (2*W.long))

def excess (ℓ : ℝ) (p : X d) (z y : ℝ) :=
  y*relativeLevel ℓ p z+w.G y-stateQ p y

theorem start (ℓ ε a b : ℝ) (Y : ℝ → X d) (z y : ℝ) :
    w.weighted ℓ ε a b Y a z y = lossFactor d*w.excess ℓ (Y a) z y := by
  simp [weighted,loss,excess,J_start]

theorem finish (ℓ ε a b : ℝ) (Y : ℝ → X d) (z y : ℝ) :
    w.weighted ℓ ε a b Y b z y =
      (lossFactor d+ε*(b-a))*w.excess ℓ (Y b) z y := by
  simp [weighted,loss,excess,J_end]

theorem low_excess (h : Invariant ε η K) (hb : InteriorBand ℓ K) (hd : d ≠ 0)
    (he : w.Valid ε) (hc : CompleteIn ε η K Y) (hv : LowChain W ℓ w.r Y v)
    (i : ℤ) (hz : z ∈ Icc 0 (innerEdge d)) (hy : y ∈ Icc 0 (innerEdge d)) :
    w.excess ℓ (Y (v i)) z y ≤ 0 := by
  let S := {s : ℝ | ∃ j : ℤ, ∃ z ∈ Icc 0 (innerEdge d), ∃ y ∈ Icc 0 (innerEdge d),
    w.excess ℓ (Y (v j)) z y = s}
  refine no_backward_growth (S := S) (lossFactor_pos hb.floor) (mul_pos h.visc W.pos)
    ?_ ?_ ⟨i,z,hz,y,hy,rfl⟩
  · refine ⟨lossFactor d,?_⟩
    rintro _ ⟨j,z,hz,y,hy,rfl⟩
    have hh := w.loss_bound h hb he (le_refl 0) (le_refl 0) (hc.2 (v j)).1
      (inner_levels hb.floor hz) (inner_levels hb.floor hy)
    rw [loss,J_start,mul_zero,add_zero] at hh
    exact hh.trans (mul_le_of_le_one_right (lossFactor_pos hb.floor).le
      (inner_levels hb.floor hy).2.le)
  rintro _ ⟨j,z,hz,y,hy,rfl⟩ hp
  have hj : j = j-1+1 := by simp
  let k := j-1
  change j = k+1 at hj
  rw [hj] at hp ⊢
  have ht := hv.steps k
  have hx := W.pos.trans_le ht.1
  have hn : 0 < w.weighted ℓ ε (v k) (v (k+1)) Y (v (k+1)) z y := by
    rw [finish]
    exact mul_pos (add_pos (lossFactor_pos hb.floor) (mul_pos h.visc hx)) hp
  obtain ⟨r,hr,s,hs,hm⟩ := w.weighted_left h hb hd he hc ⟨hx.le,ht.2⟩ (hv.sensor k)
    (right_mem_Icc.mpr (sub_pos.mp hx).le) hz hy hn
  rw [start,finish] at hm
  exact ⟨_,⟨k,r,hr,s,hs,rfl⟩,(mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left ht.1 h.visc.le) _) hp.le).trans hm⟩


theorem position_lower (h : Invariant ε η K) (hb : InteriorBand ℓ K) (hd : d ≠ 0)
    (he : w.Valid ε) (hc : CompleteIn ε η K Y) (hv : LowChain W ℓ w.r Y v)
    (t : ℝ) (hz : z ∈ Icc 0 (innerEdge d)) (hy : y ∈ Icc 0 (innerEdge d)) :
    y*relativeLevel ℓ (Y t) z + w.G y ≤ stateQ (Y t) y := by
  obtain ⟨i,hi⟩ := chain_bracket W.pos (fun i => (hv.steps i).1) t
  have hx := W.pos.trans_le (hv.steps i).1
  have hn : w.weighted ℓ ε (v i) (v (i+1)) Y t z y ≤ 0 := by
    by_contra! ha
    obtain ⟨r,hr,s,hs,hm⟩ := w.weighted_left h hb hd he hc ⟨hx.le,(hv.steps i).2⟩
      (hv.sensor i) (Ico_subset_Icc_self hi) hz hy ha
    rw [start] at hm
    exact (ha.trans_le hm).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (lossFactor_pos hb.floor).le (w.low_excess h hb hd he hc hv _ hr hs))
  have hl := nonpos_of_mul_nonpos_right hn (add_pos_of_pos_of_nonneg (lossFactor_pos hb.floor)
    (mul_nonneg h.visc.le (sub_nonneg.mpr hi.1)))
  have hj := w.J_nn (show t-v i ∈ Icc 0 (v (i+1)-v i) from
    ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩) hy.1
  change w.loss ℓ ε _ _ _ _ _ ≤ 0 at hl
  unfold loss at hl
  linarith only [hl,mul_nonneg h.visc.le hj]

theorem slope_lower (h : Invariant ε η K) (hb : InteriorBand ℓ K) (hd : d ≠ 0)
    (he : w.Valid ε) (hc : CompleteIn ε η K Y) (hv : LowChain W ℓ w.r Y v)
    (t : ℝ) (hz : z ∈ Icc 0 (innerEdge d)) :
    relativeLevel ℓ (Y t) z + w.r ≤ stateV (Y t) 0 := by
  by_contra! hn
  have hh := (h.stateQ_deriv (hc.2 t).1 (levels_open zero_level)).fun_sub
    (((hasDerivAt_id' (0:ℝ)).mul_const (relativeLevel ℓ (Y t) z)).fun_add (w.G_deriv 0))
  have he' := derivative_negative_right hh (by simpa [g,sub_neg] using hn)
  obtain ⟨y,hy,h₁⟩ := (he'.and (Ioo_mem_nhdsGT (inner_mem hb.floor).1)).exists
  rw [h.stateQ_zero (hc.2 t).1,show w.G 0 = 0 by simp [G]] at hy
  linarith only [hy,w.position_lower h hb hd he hc hv t hz (Ioo_subset_Icc_self h₁)]

end PositionBarrier
end PeriodicFronts

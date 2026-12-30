module
public import Solutions.ResponseSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Varying factors in a signed pressure integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem charge_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H) (hX : 0 ≤ X) (C : ℝ) :
    0 ≤ charge a b C H X 0 := by
  unfold charge posRate negRate
  simp only [sub_zero,mul_zero,add_zero]
  positivity

theorem multiply (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hu : 0 ≤ u) (hl : l ∈ Icc 0 k) (hr : r ≤ upper a b C H X u) :
    l*r ≤ k*charge a b C H X 0 + k*slopeCost a b C H X*u := by
  have he := (charge_zero ha hb hH hX C).trans
    (le_add_of_nonneg_right (mul_nonneg (slope_nonneg a b C H X) hu))
  exact (mul_le_mul_of_nonneg_left hr hl.1).trans
    ((mul_le_mul_of_nonneg_right hl.2 he).trans_eq (by ring))

theorem weighted_interval {F : ℝ → ℝ}
    (hp : 0 < p) (he : p ≤ q) (hr : 0 < r) (hk : 0 ≤ k)
    (hi : IntervalIntegrable F volume p q)
    (hf : ∀ t ∈ Icc p q, F t ≤ k*charge a b (C*T) H X 0 +
      k*slopeCost a b (C*T) H X*ShareBound.average (t*r) (t*r))
    (hT : 0 ≤ T) (ha : a^2+b^2 ≤ T^2)
    (hs : Allows H X C (ShareBound.average (p*r) (q*r)) V) :
    (∫ t in p..q, F t) ≤ (q-p)*k*(V*T) := by
  apply le_trans (ShareBound.majorize hp he hr hi hf)
  have hu := mul_le_mul_of_nonneg_left (hs hT ha) (mul_nonneg (sub_nonneg.mpr he) hk)
  unfold upper at hu
  linarith only [hu]

theorem continuous_blend (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hp : 0 < p) (he : p ≤ q) (hx : x ∈ levels) :
    IntervalIntegrable (fun t => blend d f w t x) volume p q :=
  by
    have hc : ContinuousOn (fun t : ℝ => (t,x)) (Icc p q) :=
      continuous_id'.continuousOn.prodMk continuousOn_const
    have hm : MapsTo (fun t : ℝ => (t,x)) (Icc p q) (Icc p q ×ˢ Icc (0:ℝ) 1) :=
      fun _ ht => ⟨ht,hx.1,hx.2.le⟩
    have hi := (blend_cont hn hf hw hp q).comp hc hm
    exact hi.intervalIntegrable_of_Icc he

theorem factor_bound (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hx : x ∈ levels) (hp : 0 < p) (hl : 0 < l) (hh : l ≤ widthEnd d f w p) :
    cutWeight (widthEnd d f w p) x ∈ Icc 0 (cutWeight l x) :=
  ⟨(cutWeight_mem (end_mem hn hf hw hp).1 hx.2.le).1,cut_anti hx.2.le hl hh⟩

end ResponseChord

end PeriodicFronts

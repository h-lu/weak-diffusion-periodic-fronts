module
public import Solutions.LimitShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous control of the crossings and inverse slopes on an entire pair
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

structure Frame (d k M c : ℝ) (f : Shape) : Prop where
  valid : f.Valid d
  pos : 0 < k
  upper : 0 < M
  coeff : 0 < c
  slope : ∀ s ∈ band, ∀ x ∈ levels, B x * f.vel s x ∈ Icc k M
  cut : ∀ s ∈ band, 1/arcWeight (f.z s) ≤ c * k^2

theorem frames (hs : floorS d < sLow) (ho : Occurs d G) (ho' : Occurs d H) :
    ∃ k M c, ∀ t, Frame d k M c (G t) ∧ Frame d k M c (H t) := by
  obtain ⟨k,M,h⟩ := bounds_of_occurs hs ho
  obtain ⟨u,v,h'⟩ := bounds_of_occurs hs ho'
  obtain ⟨p,hp,hc⟩ := cut_of_occurs hs ho
  obtain ⟨q,hq,hc'⟩ := cut_of_occurs hs ho'
  have hl := lt_min h.pos h'.pos
  have hu : 0 < max M v := h.upper.trans_le (le_max_left _ _)
  have hf : 0 < max p q / (min k u)^2 :=
    div_pos (lt_max_of_lt_left hp) (sq_pos_of_pos hl)
  refine ⟨min k u,max M v,max p q/(min k u)^2,fun t =>
    ⟨⟨h.valid t,hl,hu,hf,?_,?_⟩,⟨h'.valid t,hl,hu,hf,?_,?_⟩⟩⟩
  · intro s hb x hx
    exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (h.slope t s hb x hx)
  · intro s hb
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hl).ne']
    exact (hc t s hb).trans (le_max_left _ _)
  · intro s hb x hx
    exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (h'.slope t s hb x hx)
  intro s hb
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hl).ne']
  exact (hc' t s hb).trans (le_max_right _ _)

theorem common_mean (hf : f.Valid d) (hg : g.Valid d) (hw : Speed w)
    (hj : EqOn f.j g.j band) (hx : x ∈ levels)
    (hp : ∀ s ∈ band, a ≤ g.P s x - f.P s x) : a ≤ g.mean w x - f.mean w x := by
  have he : f.travel w = g.travel w :=
    setIntegral_congr_fun measurableSet_Icc fun _ hs => congrArg (_ * ·) (hj hs)
  apply le_of_mul_le_mul_left _ (hf.travel_pos hw)
  rw [mul_sub,hf.mean_mul hw,he,hg.mean_mul hw,Shape.travel,← integral_mul_const,
    ← integral_sub (hg.mean_integrable hw hx) (hf.mean_integrable hw hx)]
  refine setIntegral_mono_on ((hg.travel_integrable hw).mul_const _)
    ((hg.mean_integrable hw hx).sub (hf.mean_integrable hw hx)) measurableSet_Icc ?_
  intro s hs
  rw [hj hs,← mul_sub]
  exact mul_le_mul_of_nonneg_left (hp s hs)
    (mul_pos (hw.2.2.1 _ hs) (hg.j_pos hs)).le

theorem pressure_order (hf : f.Valid d) (hg : g.Valid d) (hw : Speed w)
    (hj : EqOn f.j g.j band) (hx : x ∈ levels)
    (hp : ∀ s ∈ band, a * (B x*f.vel s x * (B x*g.vel s x)) ≤
      B x * f.vel s x - B x * g.vel s x) : a ≤ g.mean w x - f.mean w x := by
  apply common_mean hf hg hw hj hx
  intro s hs
  have hu : 0 < B x*f.vel s x := (hf.frozen_at hs).1 x hx
  have hv : 0 < B x*g.vel s x := (hg.frozen_at hs).1 x hx
  change a ≤ 1/(B x*g.vel s x) - 1/(B x*f.vel s x)
  rw [div_sub_div _ _ hv.ne' hu.ne',le_div_iff₀ (mul_pos hv hu),one_mul,mul_one,
    mul_comm (B x*g.vel s x)]
  exact hp _ hs

end Entire

end PeriodicFronts

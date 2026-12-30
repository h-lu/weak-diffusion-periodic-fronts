module
public import Solutions.TwinResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of elapsed physical times and of the landing lag
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

variable {U T : Arc} (hp : Passage.Pair m η U T a b c e j o f)
include hp

theorem elapsed_compare (ht : t ∈ Icc U.start a) :
    m*(t-U.start) ≤ 800*(f t-T.start) := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,hp.start,sub_self,sub_self,mul_zero,mul_zero]
  have hm : m*(t-U.start) ≤ U.z t-U.z U.start :=
    rate_lower he hp.fst.cz.continuousOn fun x hx =>
      ⟨_,hp.fst.dz x,hp.fst.speed ⟨hx.1.le,hx.2.le.trans ht.2⟩⟩
  have hv := hp.before ht
  have h₁ : U.z t-U.z U.start = U.phase a t * U.rise a :=
    (div_mul_cancel₀ _ hp.fst.rise_pos.ne').symm
  have h₂ : T.z (f t)-T.z T.start = T.phase e (f t) * T.rise e :=
    (div_mul_cancel₀ _ hp.snd.rise_pos.ne').symm
  rw [hp.phase t ht] at h₂
  have hz := (hp.fst.phase_range ht).1
  linarith only [hm,h₁,h₂,(abs_le.mp (hp.snd.z_rate hv.1)).2,
    mul_le_mul_of_nonneg_left hp.fst.rise.2 hz,mul_le_mul_of_nonneg_left hp.snd.rise.1 hz]

theorem elapsed_lag (ht : t ∈ Icc U.start a) (hl : t-U.start ≤ L) :
    |(t-U.start)*T.h (f t)| ≤ (12000/m + 100*L)*η := by
  have hm := hp.fst.pos
  have he := hp.fst.relax
  have hv := hp.before ht
  have hL := (sub_nonneg.mpr ht.1).trans hl
  have hu := mul_le_mul_of_nonneg_left (hp.snd.h_upper hv) (sub_nonneg.mpr ht.1)
  rw [abs_le,add_mul,div_mul_eq_mul_div]
  constructor
  · rcases le_total 0 (T.h (f t)) with h|h
    · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (sub_nonneg.mpr ht.1) h)
    have hh := mul_le_mul_of_nonpos_right (elapsed_compare hp ht) h
    have hb : -(12000*η/m) ≤ (t-U.start)*T.h (f t) := by
      rw [← neg_div,div_le_iff₀ hm]
      linarith only [hh,hp.snd.elapsed_gap hv]
    linarith only [hb,mul_nonneg hL he.le]
  linarith only [hu,mul_le_mul_of_nonneg_right hl he.le,div_nonneg
    (show 0 ≤ 12000*η by positivity) hm.le]

end Twin

end PeriodicFronts

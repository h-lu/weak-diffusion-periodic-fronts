module
public import Solutions.TwinSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joining the two pressure responses on a complete turn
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

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

theorem join_legs (ha : a ≤ b) (hb : b ≤ c) (hi : IntegrableOn g (Icc a b))
    (hj : IntegrableOn g (Icc b c)) :
    (∫ t in Icc a b, g t) + (∫ t in Icc b c, g t) = ∫ t in Icc a c, g t := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le hb,← intervalIntegral.integral_of_le (ha.trans hb)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr hi)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hj)

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem sum_legs (hg : ContinuousOn g band) (hx : x ∈ levels) (N : ℕ → ℤ) (i : ℕ) :
    (A.H i).remTime (A.start N i) (A.middle N i) x -
      (∫ t in Icc (A.start N i) (A.middle N i), A.observed g i t) +
    ((A.H i).remTime (A.middle N i) (A.finish N i) x -
      (∫ t in Icc (A.middle N i) (A.finish N i), A.observed g i t)) +
      (∫ t in Icc (A.start N i) (A.finish N i), A.observed g i t) =
    (A.H i).remTime (A.start N i) (A.finish N i) x := by
  have hi := (h₀.good i).order (N i)
  have ha : A.start N i ≤ A.middle N i := hi.1.le
  have hb : A.middle N i ≤ A.finish N i := hi.2.le
  have hc : Continuous (A.observed g i) :=
    (h₀.good i).weight_cont (clampBand_cont hg).continuousOn
  have hd (l r : ℝ) := (h₀.good i).rem_int (h₀.pos i) l r hx
  have he (l r : ℝ) : IntegrableOn (A.observed g i) (Icc l r) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  unfold remTime
  rw [← join_legs ha hb (he _ _) (he _ _),← join_legs ha hb (hd _ _) (hd _ _)]
  ring

theorem response_limit (hs : Station d F) (hw : Speed w)
    (hh : Trace A (A.start N) f) : A.Response N F f w := by
  intro x hx
  obtain ⟨m,v,ho,_⟩ := hw.1
  have hl := h₀.segment_response hs hh ho.select_left hx (h₀.left_segment hs.low N)
  have hr := h₀.segment_response hs hh ho.select_right hx (h₀.right_segment hs.low N)
  have hg := response_cont hs.valid hh.cont hx
  have ht := (hl.add hr).add (h₀.transfer hs hw N hg)
  rw [zero_add,zero_add] at ht
  exact ht.congr (h₀.sum_legs hg hx N)

end Family.Valid

theorem no_family (hs : Station d F) (hf : Anchor d w F) (hw : Speed w) : NoFamily d :=
  no_family_of_response hs hf hw fun _ _ _ _ _ h _ _ hh => h.response_limit hs hw hh

end Twin

end PeriodicFronts

module
public import Solutions.TraceRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Opposite signs for small crossing spans
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open TrialFlow Sweep
variable {U F : ℝ → ℝ}

theorem along_span (hn : Near d) (hf : f.Valid d) (ha : 0 ≤ a)
    (h : controls (f.z sLow) U a) (hF : ContinuousOn F band)
    (he : ∀ s ∈ band, F s = U (f.z s)) :
    Limits F a (√(span f)) 0 := by
  have hz := hf.level low_band
  have hp := (Ceiling.crossing_interior hn hf low_band).1
  have hj {s : ℝ} (hs : s ∈ band) : diag (f.z sLow) (f.z s) ≤ span f :=
    (diag_near_end hz hp ⟨(hf.level hs).1,hf.z_anti low_band hs hs.1⟩).trans
      (sub_le_sub_left (Reset.distance_inc.monotoneOn (hf.level high_band) (hf.level hs)
        (hf.z_anti hs high_band hs.2)) _)
  have bound {s : ℝ} (hs : s ∈ band) : F s ≤ a*√(span f) := by
    rw [he _ hs]
    rcases (span_nonneg hf).eq_or_lt with hv|hv
    · have hh := (Reset.distance_inc.monotoneOn (hf.level hs) hz (hf.z_anti low_band hs hs.1))
      have hu := Reset.distance_inc.monotoneOn (hf.level high_band) (hf.level hs)
        (hf.z_anti hs high_band hs.2)
      have hx : f.z s = f.z sLow := Reset.distance_inc.injOn (hf.level hs) hz
        (by unfold span at hv; linarith only [hv,hh,hu])
      rw [hx,← hv,sqrt_zero,mul_zero]
      by_contra! he'
      let C := U (f.z sLow)/(a+1)
      have hc : 0 < C := by unfold C; positivity
      have hd := h _ (right_mem_Icc.mpr hz.1) C hc
        ((hj low_band).trans (hv.symm.le.trans (sq_nonneg _)))
      have hm : C*(a+1) = U (f.z sLow) := div_mul_cancel₀ _ (by positivity)
      linarith only [hd,hm,hc]
    exact h _ ⟨(hf.level hs).1,hf.z_anti low_band hs hs.1⟩ _ (sqrt_pos.mpr hv)
      ((hj hs).trans_eq (sq_sqrt hv.le).symm)
  refine ⟨ha,hF,?_,fun _ ht _ => bound (Cubic.level_mem (Ioc_subset_Icc_self ht))⟩
  intro t ht
  rw [zero_mul,add_zero]
  exact bound (Cubic.level_mem (Ioo_subset_Icc_self ht))

theorem span_limits (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    ∃ a b, a^2+b^2 ≤ (TrialFlow.trial d f w).Ni^2 ∧
      Limits (TrialFlow.signal f w) a (√(span f)) 0 ∧
      Limits (fun s => -TrialFlow.signal f w s) b (√(span f)) 0 := by
  obtain ⟨a,b,ha,hb,h,h₁,h₂⟩ := split_cost (regularity hr) (hf.level low_band)
    (Ceiling.crossing_interior hn hf low_band).1 (field_end hf w)
  rw [interior hf hr] at h
  exact ⟨_,_,h,along_span hn hf ha h₁ (signal_cont hf hw)
    (fun _ hs => (field_signal hf _ hs).symm),along_span hn hf hb h₂ (signal_cont hf hw).neg
      (fun _ hs => congrArg Neg.neg (field_signal hf _ hs).symm)⟩

theorem span_budget (H : ℝ) (hx : x ∈ Icc (0:ℝ) (525/1000)) :
    posRate H 0 x ^ 2 + negRate H 0 x ^ 2 ≤ (554/1000*H)^2 := by
  have hh : (x+(1-x)*(23/548))^2 + ((1-x)/5)^2 ≤ (554/1000:ℝ)^2 := by
    linarith only [hx.1,hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  unfold posRate negRate
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg H)]

end TraceCost

end PeriodicFronts

module
public import Solutions.ObservationPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided estimates on the actual observation range
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary Green TraceCost TrialFlow Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def Bound (f : Shape) (H : ℝ) :=
  ∀ x ∈ Icc (f.z sHigh) (f.z sLow), diag (f.z sLow) x ≤ H^2

theorem bound (hn : Near d) (hf : f.Valid d) (hl : l ∈ Icc 0 (f.z sHigh))
    (hk : 1/2 ≤ k) (hc : square (f.z sLow) k l ≤ H^2) : Bound f H := by
  intro x hx
  exact uniform (hf.level low_band) (Ceiling.crossing_interior hn hf low_band).1
    ⟨(hf.level high_band).1.trans hx.1,hx.2⟩ ⟨hl.1,hl.2.trans hx.1⟩ hk hc

theorem along {U F : ℝ → ℝ} (hf : f.Valid d) (ha : 0 ≤ a)
    (h : controls (f.z sLow) U a) (hF : ContinuousOn F band)
    (he : ∀ s ∈ band, F s = U (f.z s)) (hH : 0 < H) (hc : Bound f H) :
    Limits F a H 0 := by
  have hh (s : ℝ) (hs : s ∈ band) : F s ≤ a*H := by
    rw [he _ hs]
    exact h _ ⟨(hf.level hs).1,hf.z_anti low_band hs hs.1⟩ _ hH
      (hc _ ⟨hf.z_anti hs high_band hs.2,hf.z_anti low_band hs hs.1⟩)
  refine ⟨ha,hF,?_,fun _ ht _ => hh _ (Cubic.level_mem (Ioc_subset_Icc_self ht))⟩
  intro t ht
  rw [zero_mul,add_zero]
  exact hh _ (Cubic.level_mem (Ioo_subset_Icc_self ht))

def Pair (d : ℝ) (f : Shape) (w : ℝ → ℝ) (H X : ℝ) :=
  ∃ a b, a^2+b^2 ≤ (TrialFlow.trial d f w).Ni^2 ∧
    Limits (TrialFlow.signal f w) a H X ∧
    Limits (fun s => -TrialFlow.signal f w s) b H X

theorem pair_of_bound (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hH : 0 < H) (hc : Bound f H) : Pair d f w H 0 := by
  obtain ⟨a,b,ha,hb,h,h₁,h₂⟩ := split_cost (regularity hr) (hf.level low_band)
    (Ceiling.crossing_interior hn hf low_band).1 (field_end hf w)
  rw [interior hf hr] at h
  exact ⟨_,_,h,along hf ha h₁ (signal_cont hf hw)
    (fun _ hs => (field_signal hf _ hs).symm) hH hc,
    along hf hb h₂ (signal_cont hf hw).neg
      (fun _ hs => congrArg Neg.neg (field_signal hf _ hs).symm) hH hc⟩

end ObservationRate

end PeriodicFronts

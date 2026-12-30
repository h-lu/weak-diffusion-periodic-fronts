module
public import Solutions.TwinPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Passing to a single fixed test in the variance rate and in the linearized form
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

def probe (R f : ℝ → ℝ) := centeredTest R (profile f) (profile f)

def Family.compare (A : Family d) (R : ℝ → ℝ) (T U : ℕ → ℝ) (i : ℕ) :=
  centeredTest R ((A.H i).height (T i)) ((A.H i).height (U i))

def Family.drive (A : Family d) (N : ℕ → ℤ) (i : ℕ) :=
  (A.H i).integral (A.start N i) (A.finish N i)

def Family.linearized (A : Family d) (F : Shape) (w : ℝ → ℝ) (N : ℕ → ℤ) (i : ℕ) :=
  linear F w ((A.H i).height (A.start N i))

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem probe_test (hr : Law d F w v) (hh : Trace A T f) :
    (∃ C, Growth (probe (Reset.ρ F w v) f) C) ∧
    (∫ x in levels, probe (Reset.ρ F w v) f x) = 0 :=
  ⟨Weighted.centered_size hr (h₀.profile_growth hh) (h₀.profile_growth hh),
    Weighted.centered_zero hr (h₀.profile_growth hh) (h₀.profile_growth hh)⟩

theorem centered_replace {J : ℕ → ℝ → ℝ} (hr : Law d F w v)
    (hh : Trace A T f) (hu : Offset T U C) (hj : ∀ i, Growth (J i) D) :
    Tendsto (fun i => bracket (A.compare (Reset.ρ F w v) T U i) (J i) -
      bracket (probe (Reset.ρ F w v) f) (J i)) atTop (𝓝 0) := by
  have ha := h₀.freeze_height hh (Offset.self T)
  have hb := h₀.freeze_height hh hu
  have hc := ((Weighted.first_limit hr (h₀.height_growth T) ha).add
    (Weighted.first_limit hr (h₀.height_growth U) hb)).div_const (Reset.mass (Reset.ρ F w v))
  obtain ⟨L,hl⟩ := hc.abs.bddAbove_range
  obtain ⟨M,hm⟩ := Weighted.bound hr
  obtain ⟨P,hp⟩ := (h₀.probe_test hr hh).1
  refine bracket_replace (C := M*(22+22+L)) (fun i => ?_) hj hp (fun x hx => ?_)
  · exact centered_growth (h₀.height_growth T i) (h₀.height_growth U i) hr.rho_cont hm
      (hl (mem_range_self i))
  exact (((ha.point hx).add (hb.point hx)).sub hc).const_mul (Reset.ρ F w v x)

theorem drive_growth (N : ℕ → ℤ) (i : ℕ) :
    Growth (A.drive N i) (pushC k K*(2*W.long)) :=
  (h₀.good i).integral_growth (h₀.pos i) ((h₀.good i).start_lt (N i)).le
    ((h₀.good i).span (N i))

theorem linear_growth (hr : Law d F w v) (N : ℕ → ℤ) :
    ∃ D, ∀ i, Growth (A.linearized F w N i) D := by
  obtain ⟨D,_,hd⟩ := hr.linear_bound (by norm_num : (0:ℝ)<2)
  have hs (i : ℕ) := (h₀.good i).green (h₀.pos i) (A.start N i)
  exact ⟨D,fun i => ⟨hr.linear_cont (hs i).domain,hd _ _ (hs i)⟩⟩

end Family.Valid

end Twin

end PeriodicFronts

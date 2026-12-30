module
public import Solutions.TwinCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous limits of both primitives at an arbitrary sequence of times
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

def profile (f : ℝ → ℝ) (x : ℝ) := anchored f x * (-2/B x)

theorem profile_zero (f : ℝ → ℝ) : profile f 0 = 0 := by simp [profile,anchored]

theorem profile_deriv (hc : ContinuousOn f openLevels) (hx : x ∈ openLevels) :
    HasDerivAt (profile f) ((2*x*profile f x-2*f x)/B x) x := by
  have hp := (B_pos hx).ne'
  convert (level_primitive_deriv hc hx).mul
    ((hasDerivAt_const x (-2:ℝ)).div (B_deriv x) hp) using 1
  · rfl
  simp only [profile,Pi.div_apply]
  field_simp
  ring

structure Trace (A : Family d) (T : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  first : ContinuousLimit openLevels (fun i => (A.H i).first (T i)) f
  height : ContinuousLimit openLevels (fun i => (A.H i).height (T i)) (profile f)

variable {A : Family d} {T U : ℕ → ℝ} {σ : ℕ → ℕ}

namespace Trace
variable (hh : Trace A T f)
include hh

theorem along (hσ : StrictMono σ) : Trace (A.along σ) (T ∘ σ) f :=
  ⟨hh.first.reindex hσ.tendsto_atTop,hh.height.reindex hσ.tendsto_atTop⟩

theorem zero : f 0 = 0 := by
  have ht := hh.first.point (levels_open zero_level)
  simp only [Coupling.first,anchored,intervalIntegral.integral_same] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem cont : ContinuousOn f openLevels := hh.first.continuousOn

theorem value_cont : ContinuousOn (profile f) openLevels := hh.height.continuousOn

end Trace

theorem profile_limit {F : ℕ → ℝ → ℝ} (hc : ∀ i, ContinuousOn (F i) openLevels)
    (hf : ContinuousLimit openLevels F f) :
    ContinuousLimit openLevels (fun i => profile (F i)) (profile f) := by
  intro x hx
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hi : Tendsto Prod.fst l atTop := tendsto_fst
  have hy : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
  have ha := moving_primitive (g := f) (u := fun i : ℕ × ℝ => F i.1) hx hy hf.continuousOn
    (Eventually.of_forall fun i => hc i.1)
    (fun _ hz => hf.along hz (hi.comp tendsto_fst) tendsto_snd)
  have hb : Tendsto (fun i : ℕ × ℝ => -2/B i.2) l (𝓝 (-2/B x)) :=
    tendsto_const_nhds.div ((B_cont.tendsto x).comp hy) (B_pos hx).ne'
  exact ha.mul hb

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem trace (hf : ContinuousLimit openLevels (fun i => (A.H i).first (T i)) f) :
    Trace A T f := by
  exact ⟨hf,profile_limit (fun i => ((h₀.good i).first_smooth (T i)).continuousOn) hf⟩

theorem extract (T : ℕ → ℝ) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f,
    Trace (A.along σ) (T ∘ σ) f := by
  obtain ⟨σ,hσ,f,hf⟩ := h₀.compact_first T
  exact ⟨σ,hσ,f,(h₀.along hσ).trace hf⟩

end Family.Valid

end Twin

end PeriodicFronts

module
public import Solutions.TwinRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weak freezing with the two-trajectory diffusion coefficient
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

def Coupling.drift (H : Coupling d) (l t x : ℝ) :=
  H.coef t x * (H.densityMode t x - H.densityMode l x)

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem drift_limit (hs : Station d F) (hh : Trace A T f) (hu : Offset T U C)
    (hg : Growth g D) (hv : s ∈ band) (ht : Tendsto (A.sensed U) atTop (𝓝 s)) :
    Tendsto (fun i => bracket g ((A.H i).drift (T i) (U i))) atTop (𝓝 0) := by
  let G := fun i x => (A.H i).coef (U i) x * g x
  let h := fun x => F.P s x ^ 2 * g x
  have hG (i : ℕ) : Growth (G i) (elliptic k*D) :=
    hg.scale ((h₀.good i).coef_space (U i))
      (fun _ hx => (h₀.good i).coef_bound _ (levels_open hx))
  have hl (x : ℝ) (hx : x ∈ levels) : Tendsto (fun i => G i x) atTop (𝓝 (h x)) :=
    (h₀.coef_limit hs hv ht hx).mul_const _
  have he : Growth h (elliptic k*D) :=
    ⟨((Reset.pressure_cont hs.valid hv).pow 2).mul hg.cont,fun x hx =>
      le_of_tendsto (hl _ hx).abs (Eventually.of_forall fun i => (hG i).bound _ hx)⟩
  have hz := (bracket_replace hG (h₀.delta_growth T U) he hl).add (h₀.delta_test hh hu he)
  rw [zero_add] at hz
  refine hz.congr fun i => ?_
  rw [sub_add_cancel]
  exact setIntegral_congr_fun measurableSet_Ico fun x _ => by
    simp only [G,Family.delta,Coupling.drift]
    ring

theorem drift_test (hs : Station d F) (hh : Trace A T f) (hu : Offset T U C)
    (hg : Growth g D) :
    Tendsto (fun i => bracket g ((A.H i).drift (T i) (U i))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨σ,hσ,hk⟩ := strictMono_subseq_of_tendsto_atTop hj
  obtain ⟨τ,hτ,s,hv,ht⟩ := (h₀.along hk).sensor_cluster hs.low (U ∘ (j ∘ σ))
  have ha := hk.comp hτ
  exact ⟨σ ∘ τ,(h₀.along ha).drift_limit hs (hh.along ha) (hu.along ha) hg hv ht⟩

end Family.Valid

end Twin

end PeriodicFronts

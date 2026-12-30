module
public import Solutions.TwinDamped
public import Solutions.DenseCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Extraction of the first primitive without a loss of continuity at level zero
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
open scoped Classical
def project (x : ℝ) : ↥openLevels :=
  if h : x ∈ openLevels then ⟨x,h⟩ else ⟨0,levels_open zero_level⟩

theorem project_eq (hx : x ∈ openLevels) : (project x : ℝ) = x := by simp [project,hx]

theorem project_cont (hx : x ∈ openLevels) : ContinuousAt project x := by
  refine tendsto_subtype_rng.mpr ?_
  rw [project_eq hx]
  exact tendsto_id.congr' ((isOpen_Ioo.eventually_mem hx).mono fun y hy => (project_eq hy).symm)

theorem compact_open (F : ℕ → ℝ → ℝ)
    (hb : ∀ i x, x ∈ openLevels → |F i x| ≤ 2)
    (hl : ∀ i x, x ∈ openLevels → ∀ y, y ∈ openLevels →
      dist (F i x) (F i y) ≤ 10*dist x y) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f, ContinuousLimit openLevels (F ∘ σ) f := by
  let _ : Nonempty (↥openLevels) := ⟨project 0⟩
  obtain ⟨σ,hσ,g,hg⟩ := uniform_diagonal
    (fun _ i (x : ↥openLevels) => F i x) (fun _ => 2) (fun _ => 10)
    (by intro; norm_num) (fun _ i x => hb i x x.2) (fun _ i x y => hl i x x.2 y y.2)
  refine ⟨σ,hσ,fun x => g 0 (project x),?_⟩
  refine ((hg 0).compose (fun _ hx => project_cont hx) (fun _ _ => mem_univ _)).congr
    isOpen_Ioo (Eventually.of_forall fun i x hx => ?_)
  simp only [Function.comp_apply,project_eq hx]

namespace Family.Valid
variable {A : Family d} (h₀ : A.Valid W V k K)
include h₀

theorem compact_first (t : ℕ → ℝ) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f,
    ContinuousLimit openLevels (fun i => (A.H (σ i)).first (t (σ i))) f := by
  obtain ⟨σ,hσ,g,hg⟩ := compact_open (fun i => (A.H i).damped (t i))
    (fun i _ hx => (h₀.good i).damped_bound (h₀.pos i) _ hx)
    (fun i _ hx _ hy => (h₀.good i).damped_lip (h₀.pos i) _ hx hy)
  refine ⟨σ,hσ,fun x => g x/B x^2,fun x hx => ?_⟩
  have hp := ((B_cont.tendsto x).comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 x) (𝓝 x))).pow 2
  refine ((hg x hx).div hp (pow_ne_zero _ (B_pos hx).ne')).congr' ?_
  filter_upwards [tendsto_snd.eventually (isOpen_Ioo.eventually_mem hx)] with y hy
  simp only [Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (B_pos hy).ne')

end Family.Valid

end Twin

end PeriodicFronts

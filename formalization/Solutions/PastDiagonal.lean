module
public import Solutions.PastSecants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Selecting one sequence for two jointly converging fields
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

theorem Joint.uniform_estimate {α : Type*} [TopologicalSpace α]
    {F : ℕ → α → ℝ} {v : α → ℝ} (h : Joint F v)
    {S : Set α} (hs : IsCompact S) (hδ : 0 < δ) :
    ∀ᶠ i in horizon, ∀ x ∈ S, dist (F i x) (v x) < δ := by
  have ha : ∀ᶠ z : ℕ × α in horizon ×ˢ 𝓝ˢ S, dist (F z.1 z.2) (v z.2) < δ := by
    apply hs.mem_prod_nhdsSet_of_forall
    intro x _
    have hi := (h x).dist ((h.cont.tendsto x).comp tendsto_snd)
    rw [dist_self] at hi
    exact hi.eventually_lt_const hδ
  exact ha.curry.mono fun _ hi => hi.self_of_nhdsSet

theorem Joint.select_two {N J : ℕ → ST} {P : ℕ → Prop}
    (hn : Joint (fun i => Function.uncurry (N i)) (Function.uncurry n))
    (hj : Joint (fun i => Function.uncurry (J i)) (Function.uncurry m₀))
    (hp : ∀ᶠ i in horizon, P i) :
    ∃ σ : ℕ → ℕ, (∀ i, P (σ i)) ∧
      (∀ t x, Tendsto (fun i => N (σ i) t x) atTop (𝓝 (n t x))) ∧
      (∀ t x, Tendsto (fun i => J (σ i) t x) atTop (𝓝 (m₀ t x))) := by
  let S (j : ℕ) := Icc (-(j:ℝ)) j ×ˢ Icc (-(j:ℝ)) j
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  have hs (j : ℕ) : IsCompact (S j) := isCompact_Icc.prod isCompact_Icc
  have hd (j : ℕ) : 0 < δ j := by unfold δ; positivity
  choose σ hσ using fun j =>
    (hp.and ((hn.uniform_estimate (hs j) (hd j)).and (hj.uniform_estimate (hs j) (hd j)))).exists
  have he (t x : ℝ) : ∀ᶠ j in atTop, (t,x) ∈ S j := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with j hj ht
    exact ⟨abs_le.mp hj,abs_le.mp ht⟩
  have hh : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨σ,fun i => (hσ i).1,fun t x => ?_,fun t x => ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        ((he t x).mono fun j hi => ((hσ j).2.1 _ hi).le) hh)
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((he t x).mono fun j hi => ((hσ j).2.2 _ hi).le) hh)

end PastFlow

end Attract

end PeriodicFronts

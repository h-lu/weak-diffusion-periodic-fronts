module
public import Solutions.StrongAbsorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control of mass and field on a full time interval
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

theorem base_le (p q : X d) : dist (base p) (base q) ≤ dist p q := by
  rw [dist_regular]
  exact le_add_of_nonneg_right dist_nonneg

def BaseBound (U : Evolution d) (Φ : ℝ → X d) (T C : ℝ) :=
  ∀ (p : X d) s, dist (base p) (base (Φ s)) ≤ 1 →
    ∀ t ∈ Icc (0:ℝ) T, dist (base (U (base p) t)) (base (Φ (s+t))) ≤
      C*dist (base p) (base (Φ s))

theorem base_bound (hc : RegularPeriodic ε η Φ) (hε : 0 < ε) (hη : 0 < η) (ht : 0 ≤ T) :
    ∃ C > (0:ℝ), BaseBound (evolveX hε hη) Φ T C := by
  have hu : Continuous (fun p : X d => (base p).val) :=
    continuous_subtype_val.comp (continuous_base d)
  obtain ⟨M,hm⟩ := hc.compact.exists_bound_of_continuousOn hu.continuousOn
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm _ (mem_range_self 0))
  obtain ⟨C,hc',he⟩ := segment_uniform_lip hε hη ht (show 0 ≤ M+1 by positivity)
  refine ⟨C,hc',?_⟩
  intro p s hp t ha
  have hq := hm (Φ s) (mem_range_self _)
  have h₁ : ‖(base p).val‖ ≤ M+1 := by
    rw [Subtype.dist_eq,dist_eq_norm] at hp
    linarith only [norm_sub_norm_le (base p).val (base (Φ s)).val,hq,hp]
  have h₂ := hq.trans (le_add_of_nonneg_right zero_le_one)
  rw [← evolveX_complete hε hη hc.1 s ha.1,Subtype.dist_eq,shift_ambient hε hη p ha.1,
    shift_ambient hε hη (Φ s) ha.1]
  exact he _ _ _ _ (ambientFlow_segment hε hη _ ht) (ambientFlow_segment hε hη _ ht) h₁ h₂ _ ha

theorem segment_cont (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (p : X d) (s T : ℝ) :
    ContinuousOn (fun t => dist (evolveX hε hη (base p) t) (Φ (s+t))) (Icc 0 T) :=
  continuous_dist.comp_continuousOn (((evolveX_cont hε hη p).mono Icc_subset_Ici_self).prodMk
    (hc.continuous.comp (continuous_const.add continuous_id')).continuousOn)

end Strong

end Attract

end PeriodicFronts

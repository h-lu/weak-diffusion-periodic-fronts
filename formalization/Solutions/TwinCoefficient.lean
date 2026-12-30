module
public import Solutions.TwinJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Common ellipticity and pressure bounds over the full admissible class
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

def elliptic (K : ℝ) := K⁻¹*K⁻¹

theorem elliptic_pos (hK : 0 < K) : 0 < elliptic K := mul_pos (inv_pos.mpr hK) (inv_pos.mpr hK)

theorem coeff_of_bound (hs : Mix.Smooth f) (hl : ∀ x ∈ openLevels, k ≤ f x)
    (hb : ∀ x, |stretch f x| ≤ L ∧
      |deriv (stretch f) x|+|deriv (deriv (stretch f)) x| ≤ L) (hu : L ≤ M) :
    Mix.Coeff k M f := by
  have hh (x : ℝ) (hx : x ∈ openLevels) :
      |f x| ≤ L ∧ |Mix.dx f x|+|Mix.dxx f x| ≤ L := by
    have h' := hb (artanh x)
    unfold stretch at h'
    rwa [Mix.dx_tanh hs,Mix.dxx_tanh hs,tanh_artanh hx] at h'
  exact ⟨hs,hl,fun x hx => ((le_abs_self _).trans (hh x hx).1).trans hu,
    fun x hx => (hh x hx).2.trans hu⟩

def Uniform (k K : ℝ) (C : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ f g, Admits k K C f → Admits k K C g →
    Mix.Coeff (elliptic K) L (product f g) ∧ Mix.Coeff K⁻¹ L (recSlope g)

theorem uniform_bounds {D' : ℕ → ℝ} (hk : 0 < k) (hK : 0 < K) (hD : ∀ n, 0 < D' n) :
    ∃ L : ℝ, 0 < L ∧ elliptic K ≤ L ∧ Uniform k K D' L := by
  let I := {f : ℝ → ℝ // Admits k K D' f}
  let F := fun i : I × I => recSlope i.1.val
  let G := fun i : I × I => recSlope i.2.val
  have hf : SpaceJet.Through 2 (fun i => stretch (F i)) :=
    rec_through (F := fun i : I × I => i.1.val) hk hK hD (fun i => i.1.property)
  have hg : SpaceJet.Through 2 (fun i => stretch (G i)) :=
    rec_through (F := fun i : I × I => i.2.val) hk hK hD (fun i => i.2.property)
  obtain ⟨a,ha,hu⟩ := through_bound (F := F*G) (hf.mul hg)
  obtain ⟨b,hb,hv⟩ := through_bound (F := G) hg
  refine ⟨max (elliptic K) (max a b),lt_max_of_lt_left (elliptic_pos hK),le_max_left _ _,
    fun f g h₁ h₂ => ?_⟩
  let i : I × I := (⟨f,h₁⟩,⟨g,h₂⟩)
  refine ⟨coeff_of_bound ((h₁.rec_smooth hk).mul (h₂.rec_smooth hk)) (fun x hx => ?_)
    (hu i) (le_max_of_le_right (le_max_left _ _)),
    coeff_of_bound (h₂.rec_smooth hk) (fun x hx => (h₂.reciprocal hk hx).1)
      (hv i) (le_max_of_le_right (le_max_right _ _))⟩
  exact mul_le_mul (h₁.reciprocal hk hx).1 (h₂.reciprocal hk hx).1
    (inv_pos.mpr hK).le (h₁.reciprocal hk hx).2.le

end Twin

end PeriodicFronts

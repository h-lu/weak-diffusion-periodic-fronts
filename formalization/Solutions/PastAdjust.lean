module
public import Solutions.PastAligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removing a putative pure time translation in the physical approximants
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

def Tangential (ε s : ℝ) (E : ℝ → ℝ) (n : ST) (A : Vector) (b : ℝ) : Prop :=
  ∀ t : ℝ, t ≤ 0 → A.e t = b*deriv E (s+t) ∧
    ∀ x : ℝ, A.G t x = b*tangentG ε E n (s+t) x

namespace Family
variable {P : Family d}

def adjust (P : Family d) (b : ℝ) : Family d :=
  { P with phase := fun i => P.phase i + P.a i*b }

theorem Valid.adjust (h : P.Valid ε η Φ) (hf : Flight ν T κ V δ U Φ) (b : ℝ) :
    (P.adjust b).Valid ε η Φ := by
  have hv := hf.constant
  have hh := h.shift.add (h.small.mul_const b)
  rw [zero_mul,add_zero] at hh
  refine ⟨h.pos,h.small,hh,fun t => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.near t
  refine ⟨C+2*V*|b|,by positivity,?_⟩
  filter_upwards [hc] with i hi
  intro r hr
  obtain ⟨hs,hd⟩ := hi r hr
  refine ⟨hs,(dist_triangle _ (Φ (P.phase i+r)) _).trans ?_⟩
  have he := Batch.pace_dist hf (P.phase i+r) ((P.adjust b).phase i+r)
  have hz : P.phase i+r-((P.adjust b).phase i+r) = -(P.a i*b) := by
    simp only [Family.adjust]; ring
  rw [hz,abs_neg,abs_mul,abs_of_pos (h.pos i),mul_comm (P.a i),← mul_assoc] at he
  rw [add_mul]
  exact add_le_add hd he

theorem Valid.corrected (h : P.Valid ε η Φ) (ha : (P.adjust b).Valid ε η Φ)
    (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hs : ContDiff ℝ ∞ (Function.uncurry n))
    (hu : Tangential ε P.center (electric Φ) n (P.linear Φ n) b) (ht : t ≤ 0) :
    ((P.adjust b).linear Φ n).e t = 0 ∧ ((P.adjust b).linear Φ n).G t = 0 ∧
    ((P.adjust b).linear Φ n).h t = 0 := by
  have H := ha.control hε hη hc hn
  have hl : Tendsto (fun _ : ℕ => b) horizon (𝓝 b) := tendsto_const_nhds
  obtain ⟨he,hg⟩ := hu _ ht
  have h₁ := h.residual_field hε hη hc hn hl t
  rw [he,sub_self] at h₁
  have h₂ : ((P.adjust b).linear Φ n).G t = 0 := by
    funext x
    have hx := h.residual_mass hε hη hc hn hs hl t x
    rw [hg x,sub_self] at hx
    apply tendsto_nhds_unique (H.mass t x)
    simpa only [vectors,secant,Family.adjust,translates,add_right_comm (P.phase _) (P.a _ * b)]
      using! hx
  refine ⟨tendsto_nhds_unique (H.field t) ?_,h₂,?_⟩
  · simpa only [vectors,secant,Family.adjust,translates,electric,
      add_right_comm (P.phase _) (P.a _ * b)] using! h₁
  funext x
  have hd := ((ha.system hε hη hc hn hs.continuous).law t).first x
  rw [h₂] at hd
  exact hd.unique (hasDerivAt_const x (0:ℝ))

end Family

end PastFlow

end Attract

end PeriodicFronts

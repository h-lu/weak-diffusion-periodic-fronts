module
public import Solutions.CappedLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One common constant and radius for both original physical estimates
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

def Tracking (ν γ T C δ : ℝ) (U : Evolution d) (Φ : ℝ → X d) :=
  ∀ s : ℝ, ∀ p : X d, dist p (Φ s) ≤ δ →
    ∃ θ, Tracked ν γ T C (U (base p)) Φ θ (Φ s)

theorem Flight.physical (f : Flight ν T κ K ρ U Φ)
    (hf : Flow ε η U) (hp : RegularPeriodic ε η Φ)
    (hh : Tracking ν γ T C δ U Φ) (hc : 0 < C) (hg : 0 < γ) (hδ : 0 < δ)
    (hm : γ*T < κ) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ LocalBounds U Φ B ν γ R ∧ WeightedPhase U Φ B ν γ R := by
  let R := min δ (ρ/C)
  have hr : 0 < R := lt_min hδ (div_pos f.radius hc)
  let B := max (C*exp (γ*T)) (2*(allCost κ γ T K C * exp (γ*T)))
  have hb : 0 < B := (mul_pos hc (exp_pos _)).trans_le (le_max_left _ _)
  have he (s : ℝ) (p : X d) (hd : dist p (Φ s) ≤ R) :
      ∃ θ, Tracked ν γ T C (U (base p)) Φ θ (Φ s) ∧
        NearTimes T ρ (U (base p)) Φ θ := by
    obtain ⟨θ,h⟩ := hh s p (hd.trans (min_le_left _ _))
    refine ⟨θ,h,h.near f.span hc f.pos hg ?_⟩
    rw [((hf.1 (base p)).1.2.2 p rfl).1,mul_comm]
    exact (le_div_iff₀ hc).mp (hd.trans (min_le_right _ _))
  refine ⟨B,R,hb,hr,?_,?_⟩
  · intro s p hd
    obtain ⟨θ,h,_⟩ := he s p hd
    have hi := h.ordinary hp f.span hc f.pos hg
    rw [((hf.1 (base p)).1.2.2 p rfl).1] at hi
    exact ⟨fun t ht => (hi.1 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (envelope_nonneg _ _ _ _ _)),hi.2⟩
  intro s p hd
  obtain ⟨hw,hd'⟩ := small_input f.pos.le hr.le hd
  obtain ⟨θ,h,hn⟩ := he s p hd'
  have hi : weighted (exponential d ν) (U (base p) 0) (Φ s) < ⊤ := by
    rwa [((hf.1 (base p)).1.2.2 p rfl).1]
  obtain ⟨u,hu⟩ := f.fixed_all (follows hf p) hn h hm hc hi hg
  refine ⟨u,?_⟩
  have hl := decay_consequences (Φ := Φ) (u := u) f.pos.le hb hg hi
  rw [((hf.1 (base p)).1.2.2 p rfl).1] at hl
  apply hl
  intro t ht
  have hv := recover f.pos.le (hu t ht)
  rw [((hf.1 (base p)).1.2.2 p rfl).1] at hv
  refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (exp_pos _).le) (weightSize_nonneg _ _ _)

end Attract

end PeriodicFronts

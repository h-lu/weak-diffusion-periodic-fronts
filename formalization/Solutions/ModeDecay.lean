module
public import Solutions.ModeForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on finite strips from the phase correction on each period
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


namespace Mode

def Localized (J : Mode) : Prop :=
  ∃ K > (0:ℝ), ∀ t : ℝ, ∀ x ∈ openLevels, |J.G t x| ≤ K*√(B x)

theorem Localized.decay (h : J.Localized) (l r : ℝ) : J.Decay l r := by
  obtain ⟨K,_,hh⟩ := h
  exact ⟨K,fun t _ => hh t⟩

theorem Aligned.combine (h : P.Aligned T s J) (c : ℝ) :
    (P.change J (fun _ => c)).Aligned T s J := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,fun j => ?_⟩
  obtain ⟨b,hb⟩ := hh j
  refine ⟨b+c,fun t ht => ?_⟩
  have hu (e v : ℝ) : e+c*v-(b+c)*v=e-b*v := by ring
  simp only [change,hu]
  exact hb _ ht

theorem Aligned.decay (h : P.Aligned T s J) (hj : J.Localized) (hT : 0 < T) (l : ℝ) :
    P.Decay l s := by
  obtain ⟨K,hK,hg⟩ := hj
  obtain ⟨C,_,hh⟩ := h
  choose b hb using hh
  let N := ⌈(T+s-l)/T⌉₊
  obtain ⟨M,hM⟩ := ((finite_Iic N).image (fun j => |b j|)).bddAbove
  refine ⟨C+M*K,fun t ht x hx => ?_⟩
  obtain ⟨j,hj⟩ := cover_past hT (sub_nonpos.mpr ht.2)
  have hj' : j ≤ N := by
    have hv : (j : ℝ) ≤ N :=
      le_trans ((le_div_iff₀ hT).mpr (by linarith only [ht.1,hj.2])) (Nat.le_ceil _)
    exact_mod_cast hv
  have hm : |b j| ≤ M := hM ⟨j,hj',rfl⟩
  calc
    |P.G t x| ≤ |P.G t x-b j*J.G t x| + |b j*J.G t x| := by
      simpa only [sub_add_cancel] using abs_add_le (P.G t x-b j*J.G t x) (b j*J.G t x)
    _ ≤ C*√(B x)+ M*(K*√(B x)) := by
      rw [abs_mul]
      exact add_le_add ((hb j t hj).2 x hx) (mul_le_mul hm (hg t x hx)
        (abs_nonneg _) ((abs_nonneg _).trans hm))
    _ = _ := by ring

theorem Free.earlier (hf : P.Free s J) (ha : P.Aligned T s J)
    (hj : J.Localized) (hT : 0 < T) (hp : P.Equation ε η s E Q Z)
    (hj' : J.Equation ε η s E Q Z) (hε : 0 < ε) (hη : 0 < η)
    (hz : ∀ t, Z t ∈ openLevels) (l : ℝ) : P.Free l J := by
  intro b hb
  apply hf b
  intro t ht
  rcases le_total t l with hu | hu
  · exact hb t hu
  obtain ⟨he,hg⟩ := hb l le_rfl
  have hh := (hp.combine hj' (-b)).forward ((ha.combine (-b)).decay hj hT l)
    hε hη hz le_rfl (by simp [change,he])
    (fun x hx => by simp [change,hg x hx]) t ⟨hu,ht⟩
  simpa only [change,neg_mul,← sub_eq_add_neg,sub_eq_zero] using hh

end Mode


end PastFlow

end Attract

end PeriodicFronts

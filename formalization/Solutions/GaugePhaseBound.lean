module
public import Solutions.GaugeLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Controlling the variable correction relative to a local constant tangent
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

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


def shiftBound (k C M : ℝ) := C/floorV k+(C+(C/floorV k)*M+C)/(k/2)

theorem shiftBound_pos (hk : 0 < k) (hc : 0 < C) (hm : 0 < M) : 0 < shiftBound k C M := by
  have := floorV_pos hk
  unfold shiftBound
  positivity

theorem read_bound (hp : P.Bound C t) (hc : 0 ≤ C) (hz : Z t ∈ openLevels) :
    |P.read Z t| ≤ C :=
  (hp.mass _ hz).trans (mul_le_of_le_one_right hc (sqrt_le_one.mpr (B_le_one _)))

theorem bound_f (hp : P.Bound C t) (hc : 0 ≤ C) (hz : Z t ∈ openLevels)
    (h : |(P.change J f).read Z t| ≤ M) (hr : k ≤ |J.read Z t|) (hk : 0 < k) :
    |f t| ≤ (M+C)/k := by
  have he : f t * J.read Z t = (P.change J f).read Z t - P.read Z t := by
    simp only [Mode.change,Mode.read,add_sub_cancel_left]
  apply (le_div_iff₀ hk).mpr
  refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
  rw [← abs_mul,he]
  exact (abs_sub _ _).trans (add_le_add h (read_bound hp hc hz))

theorem Track.phase_bound (h : Track H₀ W k K ε η s P f) (hc : 0 < C) (hm : 0 < M)
    (hp : ∀ u ∈ H₀.P.legSet j, (P.change (neutral H₀ ε) (fun _ => b)).Jets C u)
    (hj : ∀ u, (neutral H₀ ε).Jets M u) (ht : t ∈ H₀.P.legSet j) :
    |f t-b| ≤ shiftBound k C M := by
  let J := neutral H₀ ε
  let R := P.change J (fun _ => b)
  let g := fun t => f t-b
  have he : R.change J g = matched H₀ ε P f := Mode.rebase _ _ _ _
  have hd := floorV_pos h.pos
  have hk := h.pos
  have hg (u : ℝ) (hu : u ∈ H₀.P.legSet j) (hu' : floorV k ≤ |J.e u|)
      (hz : (matched H₀ ε P f).e u = 0) : |g u| ≤ C/floorV k :=
    change_gap (P := R) (f := g) (hp u hu).field hu' hd (by rw [he,hz])
  have hv (u : ℝ) (hu : u ∈ H₀.P.legSet j) (hu' : floorV k ≤ |J.e u|)
      (hz : (matched H₀ ε P f).e u = 0) :
      |(matched H₀ ε P f).read H₀.P.z u| ≤ C+C/floorV k*M := by
    have hb := (hp u hu).change (hj u) (h.raw.combine (h.law s) b).toRegular
      (h.law s).toRegular (hg u hu hu' hz) (by positivity)
    rw [← he]
    exact read_bound hb.toBound (by positivity) (h.level u)
  have ha := time h.toReference j
  rcases le_total t (H₀.a j) with hl|hl
  · have hi : t ∈ land H₀ j := ⟨ht.1,hl⟩
    have hw := interpolation_bound (h.pair j).fst.toIncoming hi
      (hv _ (h.fst.start j) (start_lower h.toReference j) (h.entry_zero j))
      (hv _ (Ioo_subset_Icc_self ha) (field_lower h.toReference (j := j)
        (left_mem_Icc.mpr ha.2.le)) (h.leave_zero j))
    rw [← h.read_affine hi,← he] at hw
    exact (bound_f (hp t ht).toBound hc.le (h.level t) hw (read_lower h.toReference hi)
      (half_pos hk)).trans (le_add_of_nonneg_left (by positivity))
  have hi : t ∈ post H₀ j := ⟨hl,ht.2⟩
  exact (hg t ht (field_lower h.toReference hi) (h.post_zero hi)).trans
    (le_add_of_nonneg_right (by positivity))


end Gauge

end PastFlow

end Attract

end PeriodicFronts

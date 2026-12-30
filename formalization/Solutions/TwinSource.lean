module
public import Solutions.TwinFluxBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The physical source term with the derivative defect set to zero at cuts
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

namespace Coupling
variable {H : Coupling d}

open scoped Classical

def lam (H : Coupling d) (t : ℝ) := if H.regular t then H.rate t else 0

def demand (H : Coupling d) (t : ℝ) := |H.dr t|+|H.lam t|
def Bounded (H : Coupling d) (M : ℝ) := ∀ t, H.demand t ≤ M

def mobility (H : Coupling d) (t y : ℝ) := B y^2*H.coef t y
def pressure (H : Coupling d) (t y : ℝ) := B y*H.press t y
def forcing (H : Coupling d) (t y : ℝ) := H.dr t*H.mobility t y - H.lam t*H.pressure t y
def source (H : Coupling d) (t : ℝ) := restore (H.forcing t)

theorem lam_eq (ht : H.regular t) : H.lam t = H.rate t := if_pos ht

theorem lam_near (ht : H.regular t) : H.lam =ᶠ[𝓝 t] H.rate := by
  filter_upwards [H.regular_open.mem_nhds ht] with s hs
  exact lam_eq hs

theorem Bounded.nonneg (hb : H.Bounded M) : 0 ≤ M :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hb 0)

theorem pressure_eq (H : Coupling d) (t : ℝ) (hx : x ∈ openLevels) :
    H.pressure t x = inverseSlope H.Q.Q (H.f t) x := by
  rw [pressure,press,recSlope,mul_inv_rev,← mul_assoc,mul_comm (B x),mul_assoc,
    mul_inv_cancel₀ (B_pos hx).ne',mul_one,inverseSlope,one_div]

theorem D_eq (H : Coupling d) (t : ℝ) (hx : x ∈ openLevels) :
    H.mobility t x = inverseSlope H.P.Q t x*inverseSlope H.Q.Q (H.f t) x := by
  have hb := (B_pos hx).ne'
  rw [mobility,coef,product,recSlope,recSlope,inverseSlope,inverseSlope,one_div,one_div,
    mul_inv_rev,mul_inv_rev]
  field_simp

def demandC (k K : ℝ) := 3*viewC k K + 2*timeC (k/2) (levelC k K)

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem lam_bound (hc : H.Control k K η M) (t : ℝ) :
    |H.lam t| ≤ 2*timeC (k/2) (levelC k K)*M := by
  by_cases ht : H.regular t
  · rw [lam_eq ht]
    exact h₀.speed hc ht
  rw [lam,if_neg ht,abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num)
    (timeC_pos (half_pos h₀.pos) (levelC_pos h₀.pos h₀.big)).le) (hc 0).error_nn

theorem bounded : H.Bounded (demandC k K*H.amp) := by
  intro t
  rw [demandC,add_mul]
  exact add_le_add (h₀.radius t) (h₀.lam_bound h₀.control t)

theorem even₁ (t : ℝ) : EvenOn (recSlope (Plan.slope H.P.Q t)) := by
  intro x hx
  have he := (h₀.read₁ t).reg.even x hx
  rw [centered,centered,sub_left_inj] at he
  simp only [recSlope,he,B,neg_sq]

theorem even₂ (t : ℝ) : EvenOn (H.press t) := by
  intro x hx
  have he := (h₀.read₂ (H.f t)).reg.even x hx
  rw [centered,centered,sub_left_inj] at he
  simp only [press,recSlope,he,B,neg_sq]

theorem coef_even (t : ℝ) : EvenOn (H.coef t) := by
  intro x hx
  change recSlope (Plan.slope H.P.Q t) (-x)*H.press t (-x) = _
  rw [h₀.even₁ t x hx,h₀.even₂ t x hx]
  rfl

theorem flux (ht : H.Tame K L) (hl : 0 < L) (t : ℝ) :
    Flux (|H.dr t| * (19*L)+|H.lam t| * (5*L)) (H.forcing t) :=
  ((Flux.diffusion (ht t).1 (elliptic_pos h₀.big) hl (h₀.coef_even t)).scale _).sub
    ((Flux.pressure (ht t).2 (inv_pos.mpr h₀.big) hl (h₀.even₂ t)).scale _)

theorem source_bound (ht : H.Tame K L) (hl : 0 < L) (t : ℝ) (hx : x ∈ levels) :
    |B x*H.source t x| ≤ 57*L*H.demand t := by
  apply ((h₀.flux ht hl t).bound hx).trans
  unfold demand
  linarith only [mul_nonneg hl.le (abs_nonneg (H.lam t))]

theorem source_slice (ht : H.Tame K L) (hl : 0 < L) (t : ℝ) :
    Mix.Slice light (H.source t) ∧ levelSize light (H.source t) ≤ 285*L*H.demand t := by
  have hh := h₀.flux ht hl t
  obtain ⟨hi,hu⟩ := size_upper light_mem.1 hh.reg.continuousOn (fun x hx => h₀.source_bound ht hl t hx)
  exact ⟨⟨hh.centered,hi,hh.reg.continuousOn,fun _ hx =>
    hh.even.restore_even hh.smooth _ (levels_open hx)⟩,hu.trans_eq (by unfold light; ring)⟩

end Good

end Coupling

end Twin

end PeriodicFronts

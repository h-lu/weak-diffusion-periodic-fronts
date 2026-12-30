module
public import Solutions.TwinSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The compact interval containing both active levels determines the shift and crossing errors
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

def edge (k : ℝ) := 1-k/2
def rC (k : ℝ) := 2/k
def zC (k : ℝ) := (rC k+1)/k
def extraC (k K : ℝ) := (28*zC k+6*viewC k K)/levelC k K
def localC (k K : ℝ) := rC k + 2*timeC (k/2) (levelC k K)*extraC k K

theorem edge_mem (hk : 0 < k) (hu : k ≤ 1) : edge k ∈ levels := by
  unfold edge
  constructor <;> linarith only [hk,hu]

theorem active (hx : x ∈ levels) (hc : k ≤ B x) : x ∈ Icc 0 (edge k) :=
  ⟨hx.1,by unfold edge; linarith only [hc,Green.B_upper hx]⟩

theorem rC_pos (hk : 0 < k) : 0 < rC k := by unfold rC; positivity
theorem zC_pos (hk : 0 < k) : 0 < zC k := div_pos (add_pos (rC_pos hk) one_pos) hk
theorem extraC_pos (hk : 0 < k) (hK : 0 < K) : 0 < extraC k K := by
  have := zC_pos hk
  have := viewC_pos hk hK
  have hh := levelC_pos hk hK
  unfold extraC
  positivity

theorem localC_pos (hk : 0 < k) (hK : 0 < K) : 0 < localC k K :=
  add_pos (rC_pos hk) (mul_pos (mul_pos (by norm_num)
    (timeC_pos (half_pos hk) (levelC_pos hk hK))) (extraC_pos hk hK))

def Quiet (H : Coupling d) (k M : ℝ) : Prop :=
  ∀ t, ∀ x ∈ Icc 0 (edge k), |H.height t x|+|H.first t x| ≤ M

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem active₁ (t : ℝ) : H.P.z t ∈ Icc 0 (edge k) :=
  active (h₀.read₁ t).data.level (h₀.read₁ t).data.cut

theorem active₂ (t : ℝ) : H.Q.z (H.f t) ∈ Icc 0 (edge k) :=
  active (h₀.read₂ _).data.level (h₀.read₂ _).data.cut

theorem ns_estimate (ha : 0 < H.amp) (t : ℝ) :
    |H.ns t| ≤ 4*smallC k K*(root η)^2 := by
  rw [ns,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact h₀.obs h₀.control t

theorem shift_estimate (ha : 0 < H.amp) (hh : H.Quiet k M)
    (hs : 4*smallC k K*(root η)^2 ≤ M) (t : ℝ) :
    |H.nr t| ≤ rC k*M := by
  have hn := abs_le.mp ((h₀.ns_estimate ha t).trans hs)
  have hp := h₀.read₁ t
  have hq := h₀.read₂ (H.f t)
  have he (x : ℝ) (hx : x ∈ levels) (hb : k ≤ B x) : |B x*H.height t x| ≤ M :=
    Mix.abs_unit_mul (Mix.abs_B (levels_open hx))
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hh t x (active hx hb)))
  obtain ⟨hu,hv⟩ := h₀.sandwich ha t
  rw [rC,div_mul_eq_mul_div,le_div_iff₀ h₀.pos]
  rcases le_total 0 (H.nr t) with hr|hr
  · rw [abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_right hp.data.cut hr,hu,hn.2,
      (abs_le.mp (he _ hp.data.level hp.data.cut)).1]
  rw [abs_of_nonpos hr]
  linarith only [mul_le_mul_of_nonpos_right hq.data.cut hr,hv,hn.1,
    (abs_le.mp (he _ hq.data.level hq.data.cut)).2]

theorem crossing_estimate (ha : 0 < H.amp) (hh : H.Quiet k M)
    (hs : 4*smallC k K*(root η)^2 ≤ M) (t : ℝ) : |H.nz t| ≤ zC k*M := by
  rw [zC,div_mul_eq_mul_div,le_div_iff₀ h₀.pos]
  linarith only [h₀.secant ha t,h₀.shift_estimate ha hh hs t,hh t _ (h₀.active₁ t),
    abs_nonneg (H.height t (H.P.z t))]

end Good

end Coupling

end Twin

end PeriodicFronts

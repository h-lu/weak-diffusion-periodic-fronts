module
public import Solutions.TwinDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform bound on the electric difference times the elapsed physical time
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

def fieldC (k K : ℝ) := 4*sizeX (k/2) (levelC k K)
def elapsedC (k K L η : ℝ) :=
  fieldLoss (k/2) L (fieldC k K) (demandC k K) (4*smallC k K*(root η)^2) η

theorem fieldC_pos (hk : 0 < k) (hK : 0 < K) : 0 < fieldC k K :=
  mul_pos (by norm_num) (sizeX_pos (half_pos hk) (levelC_pos hk hK))

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem field_bound (ha : 0 < H.amp) (t : ℝ) : |H.nE t| ≤ fieldC k K := by
  rw [nE,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact h₀.elec h₀.control t

theorem elapsed_pos : 0 ≤ elapsedC k K W.long η := by
  have hp := h₀.pos
  have he := h₀.relax
  have h₁ := h₀.small_pos
  have h₂ := fieldC_pos h₀.pos h₀.big
  have h₃ := demandC_pos h₀.pos h₀.big
  have h₄ := W.pos.trans_le W.ordered
  unfold elapsedC fieldLoss
  positivity

theorem elapsed (ha : 0 < H.amp) (ht : t ∈ H.P.legSet n) :
    |(t-H.P.hit n)*H.nE t| ≤ elapsedC k K W.long η := by
  have hp := h₀.pair n
  rcases le_total (H.a n) t with hl|hl
  · have hh := h₀.field_gap n t
    rw [gapX,hp.field t ⟨hl,ht.2⟩,sub_self,abs_zero] at hh
    rw [nE,abs_eq_zero.mp hh.symm,zero_div,mul_zero,abs_zero]
    exact h₀.elapsed_pos
  have hi : t-H.P.hit n ≤ W.long :=
    (sub_le_sub ht.2 (le_refl _)).trans (h₀.fst.duration n).2
  have hd : 0 ≤ 4*smallC k K*(root η)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) h₀.small_pos.le) (sq_nonneg _)
  have hu := elapsed_field hp ha (W.pos.trans_le W.ordered).le (fieldC_pos h₀.pos h₀.big).le
    (demandC_pos h₀.pos h₀.big).le hd (t := t) ⟨ht.1,hl⟩ hi
  rw [nE,abs_mul,abs_div,← h₀.field_gap n,← abs_div,← abs_mul]
  apply hu
  · intro u
    rw [abs_div,h₀.field_gap n,← abs_div]
    exact h₀.field_bound ha _
  · intro u
    rw [abs_div,h₀.sensor_gap n,← abs_div]
    exact h₀.ns_estimate ha _
  intro u hv
  have hreg : H.regular u := ⟨n,⟨hv.1,hv.2.trans hp.fst.time.2⟩,hv.2.ne⟩
  have hh := h₀.nl_bound ha u
  rw [nl,lam_eq hreg,rate] at hh
  exact hh

end Good

end Coupling

end Twin

end PeriodicFronts

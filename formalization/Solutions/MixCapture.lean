module
public import Solutions.MixSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Localization at positive heights using the auxiliary power
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Envelope
variable (R : Envelope α k K)

def core (ε η C : ℝ) :=
  Icc (0:ℝ) 1 ∩ {x | η*(R.δ*ε) ≤ C*(B x)^(R.β-α)}

theorem core_compact (ε η C : ℝ) : IsCompact (R.core ε η C) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.mul
    (B_cont.rpow_const (fun _ => Or.inr (sub_nonneg.mpr R.gap.le)))))

theorem core_subset (he : 0 < ε) (hp : 0 < p) (C : ℝ) :
    R.core ε p C ⊆ levels := by
  rintro x ⟨hx,hx'⟩
  refine ⟨hx.1,hx.2.lt_of_ne ?_⟩
  intro heq
  subst x
  change p*(R.δ*ε) ≤ C*(B 1)^(R.β-α) at hx'
  rw [show B 1 = 0 by norm_num [B],Real.zero_rpow (sub_ne_zero.mpr R.gap.ne'),mul_zero] at hx'
  exact (mul_pos hp (mul_pos R.small he)).not_ge hx'

theorem core_grow (hC : 0 ≤ C) (hx : x ∈ R.core ε p C) (hy : y ∈ levels)
    (hb : B x ≤ B y) : y ∈ R.core ε p C :=
  ⟨Ico_subset_Icc_self hy,hx.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by
      rw [B]
      have h := hx.1
      nlinarith [h.1,h.2]) hb (sub_nonneg.mpr R.gap.le)) hC)⟩

theorem in_core (he : 0 ≤ ε) (hp : 0 ≤ p) (hx : x ∈ levels)
    (hu : p*R.P ε x ≤ C*power α x) : x ∈ R.core ε p C := by
  have hi := levels_open hx
  refine ⟨Ico_subset_Icc_self hx,?_⟩
  change p*(R.δ*ε) ≤ C*(B x)^(R.β-α)
  have hh : B x^(R.β-α)*power R.β x = power α x := by
    rw [power,← Real.rpow_add (B_pos hi)]
    rw [show R.β-α + -R.β = -α by ring,power]
  apply (mul_le_mul_iff_left₀ (power_pos R.β hi)).mp
  rw [mul_assoc p,mul_assoc C,hh]
  exact (mul_le_mul_of_nonneg_left (R.P_tail he hi) hp).trans hu

theorem single_capture (he : 0 < ε) {Q : ST}
    (hq : ∀ t ∈ Icc l r, ∀ x ∈ levels, Q t x ≤ C*power α x) :
    Captured l r levels (fun t x => Q t x/R.P ε x) := by
  intro p hp
  refine ⟨_,R.core_compact ε p C,R.core_subset he hp C,?_⟩
  intro t ht x hx hu
  exact R.in_core he.le hp.le hx (((le_div_iff₀
    (R.P_pos he.le (levels_open hx))).mp hu).trans (hq t ht x hx))

end Envelope

end Mix

end PeriodicFronts

module
public import Solutions.PastUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From a compact density estimate and tight tails to the full mass norm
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

namespace Family
variable {P : Family d}

def TightAt (P : Family d) (Φ : ℝ → X d) (ν t : ℝ) :=
  ∀ D > (0:ℝ), ∃ r : ℝ, ∀ᶠ i in horizon,
    gapAt ν r (P.Y i t) (Φ (P.phase i+t)) ≤ D*P.a i

theorem far_interval (hν : 0 < ν) {r : ℝ} (hx : x ∈ (Icc (d-r/ν) (d+r/ν))ᶜ) :
    r ≤ ν*|x-d| := by
  rw [mul_comm,← div_le_iff₀ hν]
  by_contra! hx'
  obtain ⟨hl,hr⟩ := abs_lt.mp hx'
  exact hx ⟨by linarith,by linarith⟩

theorem Valid.l1 (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hh : (P.linear Φ n).h t = 0) (hν : 0 < ν) (ht : P.TightAt Φ ν t) (hD : 0 < D) :
    ∀ᶠ i in horizon, (∫ x, |deltaN (P.Y i t) (Φ (P.phase i+t)) x|) ≤ D * P.a i := by
  obtain ⟨r,hr⟩ := ht (D/4) (by positivity)
  let S := Icc (d-r/ν) (d+r/ν)
  have hs : MeasurableSet S := measurableSet_Icc
  let m := volume.real S
  have hm : 0 ≤ m := measureReal_nonneg
  let a := D/2/(m+1)
  have ha : 0 < a := by unfold a; positivity
  have hb : m*a ≤ D/2 := by
    rw [show D/2 = (m+1)*a from (mul_div_cancel₀ _ (by positivity : m+1 ≠ 0)).symm]
    exact mul_le_mul_of_nonneg_right (by linarith) ha.le
  filter_upwards [hr,h.uniform_density hε hη hc hn hh (S := S) isCompact_Icc ha] with i hi hu
  let p := P.Y i t
  let q := Φ (P.phase i+t)
  have hl : (∫ x in S, |deltaN p q x|) ≤ D/2 * P.a i := by
    have hc' : IntegrableOn (fun _ : ℝ => a * P.a i) S :=
      integrableOn_const (measure_Icc_lt_top.ne)
    refine (integral_mono_ae (density_gap p q).integrableOn hc' ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem hs] with x hx hx'
      exact hx hx'
    rw [setIntegral_const,smul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (h.pos i).le
  have he := (tail_bulk hν.le hs.compl (fun _ hz => far_interval hν hz) p q).trans
    (mul_le_mul_of_nonneg_left ((bulk_le_gap ν r p q).trans hi) (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_add_compl hs (density_gap p q)]
  exact (add_le_add hl he).trans (le_of_eq (by ring))

end Family

end PastFlow

end Attract

end PeriodicFronts

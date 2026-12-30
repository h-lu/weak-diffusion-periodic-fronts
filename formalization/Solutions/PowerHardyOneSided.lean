module
public import Solutions.PowerHardySmoothPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Passing to the positive part in the potential inequality
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {U D E F : ℝ → ℝ}

theorem truncated {ε : ℝ} (hε : 0 < ε) (h : Fits l τ m a b k) (h₁ : z < 1) (hz : U z ≤ 0)
    (hu : ∀ x ∈ Ico z 1, HasDerivAt U (D x) x)
    (hd : ContinuousOn D (Ico z 1)) (hx : ∀ x ∈ Ico z 1, U x ≤ 1)
    (hi : IntegrableOn E (Ico z 1)) (hj : IntegrableOn F (Ico z 1))
    (he : ∀ x ∈ Ico z 1, 0 ≤ E x)
    (hv : ∀ x ∈ Ico z 1, 0 < U x → ((1-x)*D x)^2 ≤ (1-τ*U x)*E x)
    (hf : ∀ x ∈ Ico z 1, (l-(l-1)*U x)*F x ≤ max (U x) 0) :
    k*((∫ y in Ico z 1, F y)-(1-z)*(l*ε)) ≤ (1-z)*m^2 + ∫ y in Ico z 1, E y := by
  have hc : ContinuousOn U (Ico z 1) := fun _ ht => (hu _ ht).continuousAt.continuousWithinAt
  have ht : IntegrableOn (fun _ => l*ε) (Ico z 1) := integrableOn_const measure_Ico_lt_top.ne
  have h₀ := joint h h₁ (U := fun x => smooth ε (U x)) (D := fun x => rate ε (U x)*D x)
    (smooth_zero hε hz).le (fun x ht => (smooth_rate hε (U x)).comp x (hu x ht))
    (((rate_cont hε).comp_continuousOn hc).mul hd) (fun _ ht => smooth_le hε (hx _ ht))
    hi (hj.sub ht) he
    (fun _ ht => smooth_energy hε h.rate (hx _ ht) (he _ ht) (hv _ ht))
    (fun _ ht => smooth_charge hε h.base (hx _ ht) (hf _ ht))
  simp only [Pi.sub_apply] at h₀
  rwa [integral_sub hj ht,setIntegral_const,Real.volume_real_Ico_of_le h₁.le,smul_eq_mul] at h₀

theorem one_sided (h : Fits l τ m a b k) (h₁ : z < 1) (hz : U z ≤ 0)
    (hu : ∀ x ∈ Ico z 1, HasDerivAt U (D x) x)
    (hd : ContinuousOn D (Ico z 1)) (hx : ∀ x ∈ Ico z 1, U x ≤ 1)
    (hi : IntegrableOn E (Ico z 1)) (hj : IntegrableOn F (Ico z 1))
    (he : ∀ x ∈ Ico z 1, 0 ≤ E x)
    (hv : ∀ x ∈ Ico z 1, 0 < U x → ((1-x)*D x)^2 ≤ (1-τ*U x)*E x)
    (hf : ∀ x ∈ Ico z 1, (l-(l-1)*U x)*F x ≤ max (U x) 0) :
    k*(∫ y in Ico z 1, F y) ≤ (1-z)*m^2 + ∫ y in Ico z 1, E y := by
  let P := fun ε => k*((∫ y in Ico z 1, F y)-(1-z)*(l*ε))
  have hc : Continuous P := continuous_const.mul (continuous_const.sub
    (continuous_const.mul (continuous_const.mul continuous_id')))
  have ht : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [show P 0 = k*(∫ y in Ico z 1, F y) by simp [P]] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact truncated hε h h₁ hz hu hd hx hi hj he hv hf

end PowerHardy

end PeriodicFronts

module
public import Solutions.TwinCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Physical realization of the common coefficient bounds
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

theorem slope_mem {U : Positions} (hv : View d k K (centered U t) s (shift U t) z)
    (hx : x ∈ openLevels) : B x * Plan.slope U t x ∈ Icc k K := by
  have hy : |x| ∈ levels := ⟨abs_nonneg _,abs_lt.mpr hx⟩
  have hh := hv.data.slope _ hy
  have he : centered U t |x| = centered U t x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,hv.reg.even _ hx]
  rw [he,centered,sub_add_cancel,show B |x| = B x by simp [B,sq_abs]] at hh
  exact hh

theorem slope_smooth {U : Positions} (hv : View d k K (centered U t) s (shift U t) z) :
    Mix.Smooth (slope U t) :=
  (hv.reg.smooth.add (contDiffOn_const (c := shift U t))).congr
    (fun x _ => (sub_add_cancel (Plan.slope U t x) (shift U t)).symm)

def Covers (d : ℝ) (W : Window) (C : ℕ → ℝ) (ε η : ℝ) : Prop :=
  ∀ Y : ℝ → X d, Alternating W ε η Y → ∀ Q z, InverseFlow ε Y Q z →
    ∀ n τ ξ, |iteratedDeriv n (rescaled ε Q τ) ξ| ≤ C n

theorem covers_ev (hs : floorS d < sLow) (W : Window) :
    ∃ C, (∀ n, 0 < C n) ∧ Small (Covers d W C) := by
  obtain ⟨_,_,C,_,_,hc,ht⟩ := spatial_goal d hs W
  refine ⟨C,hc,ht.imp ?_⟩
  intro ε η _ _ hh Y hy Q z hv n τ ξ
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((hh _ hy _ _ hv).2 n τ ξ)

theorem covers_admits {P : Series d} {C D : ℕ → ℝ} (hc : Covers d W C ε η) (he : 0 < ε)
    (hp : P.Legal W ε η) (hv : View d k K (centered P.Q t) (sensor P.Y t) (shift P.Q t) (P.z t))
    (hu : ∀ n, C n ≤ D n) : Admits k K D (slope P.Q t) := by
  refine ⟨slope_smooth hv,fun x hx => slope_mem hv hx,shift P.Q t,?_,?_⟩
  · rw [abs_of_nonneg hv.data.radius.1]
    exact hv.data.radius.2
  intro n ξ
  have hh := (hc _ hp.alt _ _ hp.inv n (t*ε) ξ).trans (hu n)
  rw [show rescaled ε P.Q (t*ε) = (fun s => B (tanh s)*(Plan.slope P.Q t (tanh s) -
    shift P.Q t)) by ext s; rw [rescaled,mul_div_cancel_right₀ _ he.ne']; rfl] at hh
  exact hh

def coef (H : Coupling d) (t : ℝ) := product (slope H.P.Q t) (slope H.Q.Q (H.f t))
def press (H : Coupling d) (t : ℝ) := recSlope (slope H.Q.Q (H.f t))

def Tame (H : Coupling d) (K L : ℝ) : Prop :=
  ∀ t, Mix.Coeff (elliptic K) L (H.coef t) ∧ Mix.Coeff K⁻¹ L (H.press t)

theorem tame_ev (hs : floorS d < sLow) (W V : Window) (hk : 0 < k) (hK : 0 < K) :
    ∃ L, 0 < L ∧ elliptic K ≤ L ∧ Small fun ε η =>
      ∀ H : Coupling d, H.Good W V k K ε η → H.Tame K L := by
  obtain ⟨C,hC,h₁⟩ := covers_ev hs W
  obtain ⟨D,hD,h₂⟩ := covers_ev hs V
  obtain ⟨L,hL,hb,hu⟩ := uniform_bounds (D' := fun n => max (C n) (D n)) hk hK
    (fun n => lt_max_of_lt_left (hC n))
  refine ⟨L,hL,hb,(h₁.and h₂).imp ?_⟩
  intro ε η he _ hh H h₀ t
  exact hu _ _ (covers_admits hh.1 he h₀.fst (h₀.read₁ t) (fun n => le_max_left _ _))
    (covers_admits hh.2 he h₀.snd (h₀.read₂ (H.f t)) (fun n => le_max_right _ _))

end Coupling

end Twin

end PeriodicFronts

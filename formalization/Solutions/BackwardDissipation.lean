module
public import Solutions.EntropySchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Times of vanishing dissipation and the complete trajectory argument
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Dissipation

/-- Differentiability suffices. No absolute continuity assumption on the
entropy derivative, or compactness of arbitrary sublevels, is needed here. -/
theorem backward {H D : ℝ → ℝ} {L : ℝ} (hd : Differentiable ℝ H)
    (h₀ : ∀ t, 0 ≤ H t) (hl : ∀ t, H t ≤ L)
    (hn : ∀ t, 0 ≤ D t) (hs : ∀ t, deriv H t ≤ -D t / 512) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧ Tendsto (fun i => D (t i)) atTop (𝓝 0) := by
  have he (m : ℕ) : ∃ u : ℝ, u ≤ -(m:ℝ) ∧
      D u ≤ 512 * L * (1 / ((m:ℝ) + 1)) := by
    let a := -2*(m:ℝ) - 1
    let b := -(m:ℝ)
    have h : a < b := by unfold a b; linarith [Nat.cast_nonneg (α := ℝ) m]
    obtain ⟨u,hu,hv⟩ := exists_deriv_eq_slope H h hd.continuous.continuousOn
      (fun x _ => (hd x).differentiableWithinAt)
    refine ⟨u,hu.2.le,?_⟩
    have hx := (div_le_iff₀ (sub_pos.mpr h)).mp (hv.symm.trans_le (hs u))
    rw [show b-a = (m:ℝ)+1 by unfold a b; ring] at hx
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [hx,h₀ b,hl a]
  choose t ht hk using he
  have hlim : Tendsto (fun m : ℕ => -(m:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hδ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (512 * L)
  rw [mul_zero] at hδ
  refine ⟨t,tendsto_atBot.mpr ?_,squeeze_zero (fun i => hn _) hk hδ⟩
  intro x
  exact (hlim.eventually (eventually_le_atBot x)).mono (fun i hi => (ht i).trans hi)

end Dissipation

variable {A : ℝ → Trial} {G : ℝ → Shape} {w : ℝ → ℝ}

theorem Plan.Entropy.vanish (h : Entropy A) (hc : ∀ s, Controlled (A s)) (s : ℝ) :
    (A s).H = 0 := by
  obtain ⟨L,hl⟩ := h.1
  obtain ⟨u,hu,hv⟩ := Dissipation.backward (D := fun t => (A t).Ni^2+(A t).No^2)
    h.diff (fun t => (h.2.1 t).1) hl
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (h.strict hc)
  obtain ⟨i,hi,he⟩ := h.2.2 u hu hv
  have hk : ∀ᶠ j in atTop, u (i j) ≤ s :=
    (hu.comp hi.tendsto_atTop).eventually (eventually_le_atBot s)
  exact le_antisymm (ge_of_tendsto he (hk.mono fun _ hj => h.antitone hc hj)) (h.2.1 s).1

theorem Plan.Entropy.uniform (h : Entropy A) (hc : ∀ s, Controlled (A s))
    (s : ℝ) {y : ℝ} (hy : y ∈ levels) : (A s).h y = (A s).c :=
  (h.2.1 s).2.1.mp (h.vanish hc s) y hy

/-- The change of time in the entropy identity must cover every real diffusion
time. Its inverse is independent of the physical sequence. -/
theorem Plan.OnLimit.constant_mean (h : OnLimit d w G A) (he : Entropy A)
    (hc : ∀ s, Controlled (A s)) (s : ℝ) (hy : y ∈ levels) :
    (G s).mean w y = (G s).mean w 0 := by
  let u := 2*s/width^2
  have hw := width_pos.ne'
  have hu : u*width^2/2 = s := by
    unfold u
    field_simp
  have hf : (A u).f = G s := (h u).1.1.trans (congrArg G hu)
  have hm : (A u).w = w := (h u).1.2.1
  have eq := (he.uniform hc u hy).trans (he.uniform hc u zero_level).symm
  simp only [Trial.h,hf,hm] at eq
  exact mul_left_cancel₀ hw eq

end PeriodicFronts

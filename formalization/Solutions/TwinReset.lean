module
public import Solutions.TwinMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Verification of the exact Reset hypotheses on every bounded diffusion-time interval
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

def slow (ε : ℝ) (g : ST) (t : ℝ) := g (t/ε)

theorem coeff_data (h : Mix.Coeff k K g) (ξ : ℝ) :
    let u := fun x => g (tanh x)
    k ≤ u ξ ∧ u ξ ≤ K ∧ |deriv u ξ|+|deriv (deriv u) ξ| ≤ K := by
  dsimp only
  rw [Mix.dx_tanh h.smooth,Mix.dxx_tanh h.smooth]
  exact ⟨h.lower _ (stretch_mem ξ),h.upper _ (stretch_mem ξ),h.bounds _ (stretch_mem ξ)⟩

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem slow_cont (l r : ℝ) :
    ContinuousOn (Function.uncurry (slow ε H.diff)) (Icc l r ×ˢ openLevels) := by
  intro z hz
  exact ((h₀.diff_cont (z.1/ε) hz.2).comp (x := z)
    (f := fun u : ℝ × ℝ => (u.1/ε,u.2))
    ((continuous_fst.div_const ε).prodMk continuous_snd).continuousAt).continuousWithinAt

theorem slow_joint {S : Set ℝ} (hs : ∀ t ∈ S, H.regular (t/ε)) :
    ∀ v ∈ ({slow ε H.coef,slow ε H.diff,slow ε H.source} : Set ST),
      Joint S v := by
  have hc (t : ℝ) (_ : t ∈ S) : ContDiffAt ℝ ∞ (fun x : ℝ => x/ε) t :=
    contDiffAt_id.div_const ε
  have hm : MapsTo (fun x : ℝ => x/ε) S {t | H.regular t} := fun t ht => hs t ht
  intro v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl
  · exact h₀.coef_joint.clock hc hm
  · exact h₀.diff_joint.clock hc hm
  exact h₀.source_joint.clock hc hm

theorem source_size (hc : H.Tame K L) (hl : 0 < L) (hb : H.Bounded M) (t : ℝ) :
    levelSize light (H.source t) ≤ 285*L*M :=
  (h₀.source_slice hc hl t).2.trans (mul_le_mul_of_nonneg_left (hb t) (by positivity))

theorem reset (hc : H.Tame K L) (hl : 0 < L) (l r : ℝ) :
    Plan.Reset light (elliptic K) L l r (slow ε H.coef) (slow ε H.diff) (slow ε H.source) := by
  obtain ⟨cuts,hs⟩ := h₀.scaled_cuts l r
  have hj := h₀.slow_joint (S := Mix.times l r cuts)
    (fun t ht => hs t (Ioo_subset_Icc_self ht.1) ht.2)
  have hu := h₀.source_size hc hl h₀.bounded
  have hh (t : ℝ) := (h₀.source_slice hc hl t).1
  refine ⟨cuts,max H.amp (285*L*(demandC k K*H.amp)),h₀.slow_cont l r,
    fun v hv => (hj v hv).smooth,?_,fun t _ => ?_,?_⟩
  · exact size_integrable light_mem.1.le
      (hj (slow ε H.source) (by simp)).smooth.continuousOn
      (fun t _ => (hh (t/ε)).finite) (fun t _ => hu (t/ε))
  · have hg := (h₀.slice (t/ε)).1
    have hv := hh (t/ε)
    exact ⟨hg.centered,hg.finite,le_max_of_le_left (h₀.size_le _),
      hv.centered,hv.finite,le_max_of_le_right (hu _),
      fun x hx => ⟨hg.even _ hx,h₀.coef_even _ _ (levels_open hx),hv.even _ hx⟩,
      coeff_data (hc _).1⟩
  intro t ht hn
  exact ⟨(hc _).1.smooth.of_le (by simp),(h₀.diff_smooth _).of_le (by simp),
    fun x hx => h₀.equation hc hl (hs _ (Ioo_subset_Icc_self ht) hn) hx⟩

end Good

end Coupling

end Twin

end PeriodicFronts

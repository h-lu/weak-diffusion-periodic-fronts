module
public import Solutions.RecurExtreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Monotone inversion on a sequence of expanding-window limits
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open SpaceJet
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {I : Set ℝ} {F : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {L R : ℕ → ℝ}

theorem root (hi : IsOpen I)
    (hm : StrictMonoOn H I) (hl : l ∈ I) (he : H l = r)
    (hr : Tendsto R atTop (𝓝 r))
    (hc : ∀ x ∈ I, Tendsto (fun i => F i x) atTop (𝓝 (H x)))
    (hh : ∀ᶠ i in atTop, StrictMonoOn (F i) I ∧ L i ∈ I ∧ F i (L i) = R i) :
    Tendsto L atTop (𝓝 l) := by
  have hv := hi.mem_nhds hl
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨x,⟨hx,h₁⟩,h₂⟩ := (((eventually_mem_set.mpr hv).and
      (eventually_mem_set.mpr (Ioi_mem_nhds ha))).filter_mono
        (nhdsWithin_le_nhds (s := Iio l)) |>.and self_mem_nhdsWithin).exists
    have ht := hm hx hl h₂
    rw [he] at ht
    filter_upwards [hh,(hc x hx).eventually_lt hr ht] with i hi h
    rw [← hi.2.2] at h
    exact lt_trans h₁ ((hi.1.lt_iff_lt hx hi.2.1).mp h)
  obtain ⟨x,⟨hx,h₁⟩,h₂⟩ := (((eventually_mem_set.mpr hv).and
    (eventually_mem_set.mpr (Iio_mem_nhds ha))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi l)) |>.and self_mem_nhdsWithin).exists
  have ht := hm hl hx h₂
  rw [he] at ht
  filter_upwards [hh,hr.eventually_lt (hc x hx) ht] with i hi h
  rw [← hi.2.2] at h
  exact lt_trans ((hi.1.lt_iff_lt hi.2.1 hx).mp h) h₁

theorem anti (hi : IsOpen I)
    (hm : StrictAntiOn H I) (hl : l ∈ I) (he : H l = r)
    (hr : Tendsto R atTop (𝓝 r))
    (hc : ∀ x ∈ I, Tendsto (fun i => F i x) atTop (𝓝 (H x)))
    (hh : ∀ i, StrictAntiOn (F i) I ∧ L i ∈ I ∧ F i (L i) = R i) :
    Tendsto L atTop (𝓝 l) :=
  root (F := fun i x => -F i x) hi hm.neg hl (congrArg Neg.neg he) hr.neg
    (fun x hx => (hc x hx).neg)
    (Eventually.of_forall fun i => ⟨(hh i).1.neg,(hh i).2.1,congrArg Neg.neg (hh i).2.2⟩)

theorem average (hI : MeasurableSet I) (hI' : volume I ≠ ⊤)
    (hc : ∀ i, ContinuousOn (F i) I)
    (hb : ∀ i x, x ∈ I → |F i x| ≤ C)
    (ht : ∀ᵐ x ∂volume.restrict I, Tendsto (fun i => F i x) atTop (𝓝 (H x))) :
    Tendsto (fun i => ∫ x in I, F i x) atTop (𝓝 (∫ x in I, H x)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun i => (hc i).aestronglyMeasurable hI)
    (integrableOn_const hI')
    (fun i => (ae_restrict_mem hI).mono fun x hx => (Real.norm_eq_abs _).trans_le (hb i x hx)) ht

end Recur

end PeriodicFronts

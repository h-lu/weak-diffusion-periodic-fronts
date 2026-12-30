module
public import Solutions.RecurInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Oriented integral limits with both endpoints moving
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

variable {L R : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {H : ℝ → ℝ}

theorem short (hl : Tendsto L atTop (𝓝 l))
    (hc : ∀ᶠ i in atTop, ∀ x ∈ uIcc l (L i), |F i x| ≤ C) :
    Tendsto (fun i => ∫ x in l..L i, F i x) atTop (𝓝 0) := by
  have ht := (hl.sub_const l).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_zero_right]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hc] with i hi
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
    (Real.norm_eq_abs _).trans_le (hi x (Ioc_subset_Icc_self hx))

theorem primitive (hc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hb : ∀ i x, x ∈ Icc a b → |F i x| ≤ C)
    (ht : ∀ x ∈ Icc a b, Tendsto (fun i => F i x) atTop (𝓝 (H x)))
    (hl : Tendsto L atTop (𝓝 l)) (hl' : l ∈ Icc a b)
    (he : ∀ᶠ i in atTop, L i ∈ Icc a b) :
    Tendsto (fun i => ∫ x in a..L i, F i x) atTop (𝓝 (∫ x in a..l, H x)) := by
  have hi : Icc a l ⊆ Icc a b := Icc_subset_Icc_right hl'.2
  have hu := average (H := H) (F := F) measurableSet_Icc measure_Icc_lt_top.ne
    (fun i => (hc i).mono hi) (fun i _ hx => hb i _ (hi hx))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hx => ht _ (hi hx))
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl'.1] at hu
  have hv := short (F := F) (C := C) hl
    (he.mono fun i hh _ hx => hb i _ (ordConnected_Icc.uIcc_subset hl' hh hx))
  rw [← add_zero (∫ x in a..l, H x)]
  refine (hu.add hv).congr' ?_
  filter_upwards [he] with i hh
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hc i).mono (ordConnected_Icc.uIcc_subset
      (left_mem_Icc.mpr (hl'.1.trans hl'.2)) hl')).intervalIntegrable
    ((hc i).mono (ordConnected_Icc.uIcc_subset hl' hh)).intervalIntegrable

theorem oriented (hc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hb : ∀ i x, x ∈ Icc a b → |F i x| ≤ C)
    (ht : ∀ x ∈ Icc a b, Tendsto (fun i => F i x) atTop (𝓝 (H x)))
    (hh : ContinuousOn H (Icc a b))
    (hl : Tendsto L atTop (𝓝 l)) (hl' : l ∈ Icc a b) (he : ∀ i, L i ∈ Icc a b)
    (hr : Tendsto R atTop (𝓝 r)) (hr' : r ∈ Icc a b) (hf : ∀ i, R i ∈ Icc a b) :
    Tendsto (fun i => ∫ x in L i..R i, F i x) atTop (𝓝 (∫ x in l..r, H x)) := by
  have sub {g : ℝ → ℝ} {u v : ℝ} (hg : ContinuousOn g (Icc a b))
      (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      (∫ x in a..v, g x) - (∫ x in a..u, g x) = ∫ x in u..v, g x := by
    exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      ((hg.mono (ordConnected_Icc.uIcc_subset
        (left_mem_Icc.mpr (hu.1.trans hu.2)) hu)).intervalIntegrable)
      ((hg.mono (ordConnected_Icc.uIcc_subset hu hv)).intervalIntegrable)).symm
  rw [← sub hh hl' hr']
  exact ((primitive hc hb ht hr hr' (Eventually.of_forall hf)).sub
    (primitive hc hb ht hl hl' (Eventually.of_forall he))).congr
      fun i => sub (hc i) (he i) (hf i)

end Recur

end PeriodicFronts

module
public import Solutions.TwoSigmoids
public import Solutions.FoldGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Collapse of an invariant set on a compressed branch
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan Scalar
open scoped Topology
set_option autoImplicit false
variable {d ε η x y : ℝ} {Y : ℝ → X d} {K : Set (X d)}

def stateField (q : X d) := field (base q)
def stateSensor (q : X d) := observe (base q)

theorem stateField_cont (d : ℝ) : Continuous (stateField (d := d)) :=
  (continuous_field d).comp (continuous_base d)
theorem stateSensor_cont (d : ℝ) : Continuous (stateSensor (d := d)) :=
  (continuous_observe d).comp (continuous_base d)

theorem ClassicalOn.field_deriv (h : ClassicalOn ε η univ Y) (t : ℝ) :
    HasDerivAt (electric Y) (beta * (R (electric Y t) - sensor Y t) / η) t :=
  h.2.2.1 t (mem_univ _)

theorem ClassicalOn.field_cont (h : ClassicalOn ε η univ Y) : Continuous (electric Y) :=
  continuous_iff_continuousAt.mpr fun t => (h.field_deriv t).continuousAt

theorem ClassicalOn.sensor_cont (h : ClassicalOn ε η univ Y) : Continuous (sensor Y) :=
  (stateSensor_cont _).comp (continuousOn_univ.mp h.1)

theorem ClassicalOn.turning (h : ClassicalOn ε η univ Y) (hη : 0 < η)
    {t : ℝ} (ht : IsLocalExtr (electric Y) t) : R (electric Y t) = sensor Y t := by
  have he := ht.hasDerivAt_eq_zero (h.field_deriv t)
  rw [div_eq_zero_iff] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp (he.resolve_right hη.ne')).resolve_left
    (by norm_num [beta]))

theorem ramp_sensor (hε : 0 < ε) (hx : 0 < x) (d : ℝ) :
    4*ramp (7*x/ε) (0-d) =
    reading (floorS d) (4*ε/7) (7*|d|/ε) x := by
  have hk : 0 < 7*x/ε := by positivity
  unfold reading tailLog floorS
  rw [zero_sub]
  rcases le_total 0 d with hd | hd
  · rw [max_eq_right (by linarith : -d ≤ 0), abs_of_nonneg hd,
      show -(7*d/ε*x) = 7*x/ε * -d by ring,ramp]
    field_simp
    ring
  rw [max_eq_left (by linarith : 0 ≤ -d),abs_of_nonpos hd,
    show -(7*(-d)/ε*x) = 7*x/ε * d by ring]
  have he := ramp_reflect hk (-d)
  rw [neg_neg] at he
  rw [show ramp (7*x/ε) (-d) = -d + ramp (7*x/ε) d by linarith, ramp]
  field_simp

namespace Invariant

theorem field_range (h : Invariant ε η K) (hne : K.Nonempty) :
    ∃ m ∈ K, ∃ M ∈ K, IsMinOn stateField K m ∧ IsMaxOn stateField K M ∧
      R (stateField m) = stateSensor m ∧ R (stateField M) = stateSensor M := by
  obtain ⟨m,hm,hm'⟩ := h.compact.exists_isMinOn hne (stateField_cont _).continuousOn
  obtain ⟨M,hM,hM'⟩ := h.compact.exists_isMaxOn hne (stateField_cont _).continuousOn
  refine ⟨m,hm,M,hM,hm',hM',?_,?_⟩
  · obtain ⟨Y,hy,rfl⟩ := h.through _ hm
    exact hy.1.turning h.relax (Or.inl (Eventually.of_forall fun t => hm' (hy.2 t).1))
  obtain ⟨Y,hy,rfl⟩ := h.through _ hM
  exact hy.1.turning h.relax (Or.inr (Eventually.of_forall fun t => hM' (hy.2 t).1))

theorem upper_reading (h : Invariant ε η K) (hx : 0 < x)
    (hf : ∀ p ∈ K, stateField p ≤ -x) {q : X d} (hq : q ∈ K) :
    stateSensor q ≤ reading (floorS d) (4*ε/7) (7*|d|/ε) x := by
  have hε := h.visc
  have hb := h.upper_ramp (show 0 < 7*x/ε by positivity)
    (fun p hp => by rw [mul_div_cancel₀ _ hε.ne',F]; change 7*stateField p ≤ _; linarith [hf p hp]) hq 0
  rw [← ramp_sensor h.visc hx]
  rw [cumulative_zero] at hb
  unfold stateSensor
  linarith only [hb]

theorem lower_reading (h : Invariant ε η K) (hx : 0 < x)
    (hf : ∀ p ∈ K, -x ≤ stateField p) {q : X d} (hq : q ∈ K) :
    reading (floorS d) (4*ε/7) (7*|d|/ε) x ≤ stateSensor q := by
  have hε := h.visc
  have hb := h.lower_ramp (show 0 < 7*x/ε by positivity)
    (fun p hp => by rw [mul_div_cancel₀ _ hε.ne',F]; change _ ≤ 7*stateField p; linarith [hf p hp]) hq 0
  rw [← ramp_sensor h.visc hx]
  rw [cumulative_zero] at hb
  unfold stateSensor
  linarith only [hb]

theorem constant_negative (h : Invariant ε η K) (hx : 0 < x)
    (hf : ∀ p ∈ K, stateField p = -x) (hne : K.Nonempty) :
    ∃ q ∈ equilibria d ε η, K = {q} := by
  have hε := h.visc
  have hk : 0 < 7*x/ε := by positivity
  have he : ∀ q ∈ K, density (base q) =ᵐ[volume] sigmoid (7*x/ε) d := by
    intro q hq
    have hv : cumulative q = fun z => ramp (7*x/ε) (z-d) := by
      have hF : ∀ p ∈ K, F (field (base p)) = -(ε*(7*x/ε)) := by
        intro p hp
        rw [mul_div_cancel₀ _ hε.ne',F]
        change 7*stateField p = _
        rw [hf p hp]
        ring
      exact funext fun z => le_antisymm (h.upper_ramp hk (fun p hp => (hF p hp).le) hq z)
        (h.lower_ramp hk (fun p hp => (hF p hp).ge) hq z)
    obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hq
    refine (hn.version 0).symm.trans (Eventually.of_forall fun z => ?_)
    have hd := hn.cumulative_space 0 z
    rw [hv] at hd
    exact hd.unique (ramp_deriv hk d z)
  obtain ⟨q,hq⟩ := hne
  have eq (p : X d) (hp : p ∈ K) : p = q := base_injective
    (data_ext ((he _ hp).trans (he _ hq).symm) ((hf p hp).trans (hf q hq).symm))
  obtain ⟨Y,hy,_⟩ := h.through _ hq
  refine ⟨q,?_,Subset.antisymm (fun p hp => eq p hp) (singleton_subset_iff.mpr hq)⟩
  change ClassicalOn ε η univ (fun _ => q)
  rw [← show Y = fun _ => q from funext fun t => eq _ (hy.2 t).1]
  exact hy.1

theorem compressed (h : Invariant ε η K) (hne : K.Nonempty)
    (hS : sLow ≤ floorS d) {a : ℝ} (ha : 0 < a) (hε : 5*(4*ε/7) < a^3)
    (hu : ∀ p ∈ K, stateField p ≤ -a)
    (hside : (∀ p ∈ K, stateField p ≤ eL) ∨ (∀ p ∈ K, eL ≤ stateField p)) :
    ∃ q ∈ equilibria d ε η, K = {q} := by
  obtain ⟨m,hm,M,hM,h₁,h₂,em,eM⟩ := h.field_range hne
  let x := -stateField M
  let y := -stateField m
  have hx₀ : a ≤ x := by unfold x; linarith [hu M hM]
  have hx := ha.trans_le hx₀
  have hy : x ≤ y := neg_le_neg (h₁ hM)
  have hh (p : X d) (hp : p ∈ K) :
      stateSensor p ∈ Icc (reading (floorS d) (4*ε/7) (7*|d|/ε) y)
        (reading (floorS d) (4*ε/7) (7*|d|/ε) x) :=
    ⟨h.lower_reading (hx.trans_le hy) (by simpa [y] using
      (show ∀ r ∈ K, stateField m ≤ stateField r from fun _ hr => h₁ hr)) hp,
     h.upper_reading hx (by simpa [x] using
      (show ∀ r ∈ K, stateField r ≤ stateField M from fun _ hr => h₂ hr)) hp⟩
  have hε₀ := h.visc
  have he : x = y := compressed_extrema hS (c := 4*ε/7) (k := 7*|d|/ε)
    (by positivity) (by positivity) hx (hε.trans_le (pow_le_pow_left₀ ha.le hx₀ 3)) hy
    (hside.imp (fun h => neg_le_neg (h M hM)) (fun h => neg_le_neg (h m hm)))
    (by rw [show -x = stateField M by simp [x],eM]; exact hh _ hM)
    (by rw [show -y = stateField m by simp [y],em]; exact hh _ hm)
  refine h.constant_negative hx (fun p hp => ?_) hne
  change -stateField M = -stateField m at he
  rw [show -x = stateField M by simp [x]]
  exact le_antisymm (h₂ hp) ((neg_injective he).le.trans (h₁ hp))

end Invariant
end PeriodicFronts

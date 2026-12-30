module
public import Solutions.EdgeUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Supplying the drift and all uniform bounds from the coupled first return
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
variable {W : Window} {k M L b N T c : ℝ}

namespace Realized
variable (h : Realized k M ε η Y n)
include h

theorem drift_bound (hc : c ∈ Icc M⁻¹ k⁻¹) (_hk : 0 < k) (hM : 0 < M)
    (t : ℝ) : |edgeDrift ε Y c t| ≤ 14+2*k⁻¹ := by
  have hp := (inv_pos.mpr hM).trans_le hc.1
  refine (abs_add_le _ _).trans (add_le_add (h.field t) ?_)
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos h.visc,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (by linarith only [h.unit]) hc.2 hp.le (by norm_num)

theorem primitive_bound (hc : c ∈ Icc M⁻¹ k⁻¹) (hk : 0 < k) (hM : 0 < M)
    (ht : t ∈ Icc (0:ℝ) T) :
    |anchored (edgeDrift ε Y c) t| ≤ (14+2*k⁻¹)*T := by
  have hd := edgeDrift_cont h.classical c
  have hh := slope_bound (anchored_deriv hd) (h.drift_bound hc hk hM) 0 t
  rw [show anchored (edgeDrift ε Y c) 0 = 0 from intervalIntegral.integral_same,
    sub_zero,sub_zero,abs_of_nonneg ht.1] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))

theorem variation_bound (hc : c ∈ Icc M⁻¹ k⁻¹) (hk : 0 < k) (hM : 0 < M)
    (t x : ℝ) : |edgePressure d n t x-c| ≤ 2*k⁻¹ := by
  have hh := h.pressure_range hk t x
  have hi := inv_pos.mpr hM
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_of_pos (hi.trans_le hh.1)).le.trans hh.2)
    ((abs_of_pos (hi.trans_le hc.1)).le.trans hc.2))

theorem flux_bound (hc : c ∈ Icc M⁻¹ k⁻¹) (hk : 0 < k) (hM : 0 < M)
    (hl : ∀ i : Stretched.Index k M, ∀ x, |deriv (Stretched.pressureFamily i) x| ≤ L)
    (t x : ℝ) : |edgeFlux d n c t x| ≤ L + 2*(2*k⁻¹) := by
  obtain ⟨i,_,he⟩ := h.indices t
  refine (abs_sub _ _).trans (add_le_add (by rw [he]; exact hl i x) ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_tanh_lt_one x).le)
    (h.variation_bound hc hk hM t x) (abs_nonneg _) (by norm_num)

/-- All data are obtained from the same physical profile. -/
theorem location_bound (hk : 0 < k) (hM : 0 < M)
    (hl : ∀ i : Stretched.Index k M, ∀ x, |deriv (Stretched.pressureFamily i) x| ≤ L)
    (ht : 0 < T) (hp : Function.Periodic Y T)
    (hb : 0 < b) (hbk : b ≤ k) (hbm : b ≤ M⁻¹)
    (hn : M ≤ N) (hr : k⁻¹ ≤ N) (hj : 2*k⁻¹ ≤ N) (hf : L+2*(2*k⁻¹) ≤ N)
    (hd : (14+2*k⁻¹)*T ≤ N) (hT : T ≤ N) (hs : factor N*ε*T ≤ weight b)
    (t : ℝ) (hx : 0 ≤ x) :
    |edgeRate ε Y T * edgePosition d n t x-x| ≤ location N := by
  let c := edgeRate ε Y T
  have hc := h.rate_range hk ht hp
  let r : Profile b N := {
    T := T
    ε := ε
    c := c
    Q := edgePosition d n
    V := edgeSlope d n
    P := edgePressure d n
    R := edgeFlux d n c
    D := anchored (edgeDrift ε Y c)
    A := edgeDrift ε Y c
    lower := hb
    rate := ⟨hbm.trans hc.1,hc.2.trans hr⟩
    duration := ht
    upper := hT
    viscosity := h.visc
    small := hs
    smooth := h.profile.edge_smooth
    periodic := h.profile.edge_periodic hp
    zero := fun s => by rw [edgePosition,tanh_zero,h.profile.quantile_zero]
    slope := h.profile.edge_space
    bounds := fun u v => ⟨hbk.trans (h.slope_range u v).1,(h.slope_range u v).2.trans hn⟩
    reciprocal := fun _ _ => rfl
    mean := h.profile.edge_mean h.classical h.visc h.relax ht hp
    fluctuation := fun u v => (h.variation_bound hc hk hM u v).trans hj
    flux := fun _ _ => rfl
    flux_bound := fun u v => (h.flux_bound hc hk hM hl u v).trans hf
    primitive := anchored_deriv (edgeDrift_cont h.classical c)
    start := intervalIntegral.integral_same
    stop := edgeDrift_stop h.classical h.visc ht
    drift := fun _ hu => (h.primitive_bound hc hk hM hu).trans hd
    time := h.profile.edge_time c }
  exact r.position t hx

end Realized

theorem uniform_location (hk : 0 < k) (hM : 0 < M) (W : Window) (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Small fun ε η => ∀ (Y : ℝ → X d) (T : ℝ) (n : ST),
      FirstReturn W ε η Y T → Realized k M ε η Y n →
      ∀ t x : ℝ, 0 ≤ x → |edgeRate ε Y T * edgePosition d n t x-x| ≤ C := by
  obtain ⟨L,hL,hl⟩ := Stretched.pressure_gradient hk hM
  let b := min k M⁻¹
  let A := 2*W.long
  let N := M + k⁻¹ + 2*k⁻¹ + (L+2*(2*k⁻¹)) + (14+2*k⁻¹)*A + A
  have hw := W.pos.trans_le W.ordered
  have hb : 0 < b := lt_min hk (inv_pos.mpr hM)
  have hA : 0 < A := by unfold A; positivity
  have hi := inv_pos.mpr hk
  have hj : 0 < (14+2*k⁻¹)*A := by positivity
  have hN : 0 < N := by unfold N; positivity
  have ht := ((visc_zero.const_mul (factor N)).mul_const A).eventually_lt_const
    (show factor N*0*A < weight b by simpa only [mul_zero,zero_mul] using weight_pos hb)
  refine ⟨location N,location_pos hN,small_iff.mpr ?_⟩
  filter_upwards [ht] with z hz Y T n hr h t x hx
  have hT : T ≤ A := hr.bound.2
  refine h.location_bound hk hM hl hr.bound.1 hr.2.2.1.2.1 hb (min_le_left _ _)
    (min_le_right _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hx
  · unfold N; linarith
  · unfold N; linarith
  · unfold N; linarith
  · unfold N; linarith
  · refine (mul_le_mul_of_nonneg_left hT (show 0 ≤ 14+2*k⁻¹ by positivity)).trans ?_
    unfold N; linarith
  · refine hT.trans ?_
    unfold N; linarith
  exact (mul_le_mul_of_nonneg_left hT (mul_nonneg (factor_pos N).le h.visc.le)).trans hz.le

end Edge
end PeriodicFronts

module
public import Solutions.PulseDatum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact deficit plateau and moment cost for every real nonnegative order
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
open scoped ENNReal
variable {m L r u : ℝ}

theorem plateau (hr : 2 ≤ r) (hl : r ≤ L-2) (d m : ℝ) :
    (∫ z in (d-r)..(d+r), pulse d L m massBump z) = -m := by
  have he : (∫ z in Ioc (d-r) (d+r), shifted d L massBump z) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
    exact massBump_zero ((show 2 ≤ x+(-d+L) by linarith only [hx.1,hl]).trans (le_abs_self _))
  have hi : (∫ z in Ioc (d-r) (d+r), shifted d 0 massBump z) = 1 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (shifted_one _ _)
    intro z hz
    apply massBump_zero
    by_contra! hv
    obtain ⟨ha,hb⟩ := abs_lt.mp hv
    exact hz ⟨by linarith only [ha,hr],by linarith only [hb,hr]⟩
  rw [intervalIntegral.integral_of_le (show d-r ≤ d+r by linarith)]
  unfold pulse
  rw [integral_const_mul,integral_sub (shifted_int _ _).integrableOn
    (shifted_int _ _).integrableOn,he,hi]
  ring

theorem outside {z : ℝ} (hL : 0 ≤ L) (hz : L+2 < |z-d|) :
    pulse d L m massBump z = 0 := by
  have hh (a : ℝ) (ha : a ∈ Icc (0:ℝ) L) : shifted d a massBump z = 0 := by
    apply massBump_zero
    have he := abs_sub (z+(-d+a)) a
    rw [show z+(-d+a)-a = z-d by ring,abs_of_nonneg ha.1] at he
    linarith [ha.2]
  rw [pulse,hh _ (right_mem_Icc.mpr hL),hh _ (left_mem_Icc.mpr hL),sub_self,mul_zero]

structure Input (Y : ℝ → X d) (p : X d) (L m : ℝ) : Prop where
  distance : dist p (Y 0) ≤ pulseCost*m
  version : deltaN p (Y 0) =ᵐ[volume] pulse d L m massBump

theorem inputs (hn : FullProfile ε Y n) :
    ∃ b : ℝ, 0 < b ∧ ∀ L : ℝ, 4 ≤ L → ∀ m ∈ Ioc (0:ℝ) b, ∃ p, Input Y p L m := by
  obtain ⟨b,hb,ha⟩ := available hn
  refine ⟨b,hb,fun L hL m hm => ?_⟩
  have h := pulse_jet d L hm.1
  have hi : ∀ᵐ z, density (base (Y 0)) z + value (h.vector 0) z ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hn.version 0,h.vector_ae 0] with z hz hz'
    rw [← hz,hz']
    exact ha L hL m hm z
  obtain ⟨p,hp,he⟩ := (h.tangent d 0 (pulse_zero _ _ _)).realize _ hi
  refine ⟨p,?_,he.trans (h.vector_ae 0)⟩
  rw [← dist_coords,hp,dist_add_self_left]
  exact pulse_norm d L hm.1

namespace Input
variable (h : Input Y p L m)
include h

theorem initial (hn : FullProfile ε Y n) (hr : 2 ≤ r) (hl : r ≤ L-2) :
    missing (base p) r = m := by
  have he := missing_sub (base (Y 0)) (base p) r
  rw [vanishes hn,zero_sub] at he
  have hi : (∫ z in (d-r)..(d+r), deltaN p (Y 0) z) = -m :=
    (intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae h.version)).trans
      (plateau hr hl d m)
  exact neg_injective (he.trans hi)

theorem weighted_bound (hL : 0 ≤ L) (hu : 0 ≤ u) :
    weighted (moment d u) p (Y 0) ≤ ENNReal.ofReal ((1+(L+2))^u*(pulseCost*m)) := by
  let A := (1+(L+2))^u
  have hA : 1 ≤ A := one_le_rpow (by linarith) hu
  have hp := zero_le_one.trans hA
  have hh : (∫⁻ z, ENNReal.ofReal (moment d u z * |deltaN p (Y 0) z|)) ≤
      ∫⁻ z, ENNReal.ofReal (A * |deltaN p (Y 0) z|) := by
    refine lintegral_mono_ae ?_
    filter_upwards [h.version] with z hz
    apply ENNReal.ofReal_le_ofReal
    rcases le_or_gt |z-d| (L+2) with he|he
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (by linarith : 1+|z-d| ≤ 1+(L+2)) hu) (abs_nonneg _)
    rw [hz,outside hL he,abs_zero,mul_zero,mul_zero]
  refine (add_le_add le_rfl hh).trans ?_
  have hi : Integrable (fun z => A*|deltaN p (Y 0) z|) :=
    (difference_integrable _ _).abs.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => mul_nonneg hp (abs_nonneg _)),integral_const_mul,
    ← ENNReal.ofReal_add (hDist_nonneg _ _)
      (mul_nonneg hp (integral_nonneg (fun _ => abs_nonneg _)))]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.distance hp)
  rw [dist_as_sum,mul_add]
  exact add_le_add (le_mul_of_one_le_left (hDist_nonneg _ _) hA) le_rfl

end Input
end Pulse
end PeriodicFronts

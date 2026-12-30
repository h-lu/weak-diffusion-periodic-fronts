module
public import Solutions.EdgePhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Stretched pressure derivatives and uniform data for all physical first returns
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

open SpaceJet
variable {W : Window} {k M T : ℝ}

namespace Stretched

def pressureFamily : Family k M := V⁻¹

theorem pressure_bounds (hk : 0 < k) (hM : 0 < M) (j : ℕ) :
    Through j (pressureFamily : Family k M) := by
  have hv : Through j (V : Family k M) :=
    (spatial_estimates hk hM j).add ((weight_family j).mul (radius_bound hM j))
  exact hv.inv hk (fun i x => (V_range i x).1)

theorem pressure_gradient (hk : 0 < k) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ i : Index k M, ∀ x, |deriv (pressureFamily i) x| ≤ L := by
  obtain ⟨L,hL,h⟩ := (pressure_bounds hk hM 1).bound 1 le_rfl
  exact ⟨L,hL,fun i x => by simpa only [dx_one,Pi.one_apply,mul_one] using h i x⟩

end Stretched

theorem FullProfile.edge_stretched (hn : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (hk : 0 < k)
    (hr : ∀ t, stateR (Y t) ≤ M) (hw : ∀ t, WeightedBounds (Y t) k M) :
    ∃ i : Stretched k M, ∀ t, edgeSlope d n t = Stretched.V (i,ε*t) := by
  let Q := quantile d n
  let i : Stretched k M :=
    ⟨rescaled ε Q,fun t => shift Q (t/ε),fun t => inverseSlope Q (t/ε) 0,
      hn.rescaled_smooth hc hε hη,
      fun t => by
        change |shift (quantile d n) (t/ε)| ≤ M
        rw [abs_of_pos (hn.shift_pos _),← hn.stateR_eq]
        exact hr _,
      fun t => by
        have hv := (hn.weighted (hw (t/ε)) (levels_open zero_level)).1
        rw [show B 0 = 1 by norm_num [B],one_mul] at hv
        change |inverseSlope (quantile d n) (t/ε) 0| ≤ 1/k
        rw [inverseSlope,abs_of_pos (one_div_pos.mpr (hk.trans_le hv))]
        exact one_div_le_one_div_of_le hk hv,
      fun t x => by
        dsimp only [Q]
        rw [hn.rescaled_value]
        exact hn.weighted (hw (t/ε)) (stretch_mem x),
      hn.rescaled_time hc hε hη⟩
  refine ⟨i,fun t => ?_⟩
  ext x
  change _ = rescaled ε (quantile d n) (ε*t) x + stretchWeight x *
    shift (quantile d n) (ε*t/ε)
  rw [hn.rescaled_value,mul_div_cancel_left₀ _ hε.ne']
  rfl

namespace Edge

/-- A common family for the physical spatial jets, retaining the time scale
and the pressure at all signed levels of a single physical solution. -/
structure Realized (k M ε η : ℝ) (Y : ℝ → X d) (n : ST) : Prop where
  profile : FullProfile ε Y n
  classical : ClassicalOn ε η univ Y
  visc : 0 < ε
  relax : 0 < η
  unit : ε ≤ 1
  field : ∀ t, |F (electric Y t)| ≤ 14
  representation : ∃ i : Stretched k M, ∀ t, edgeSlope d n t = Stretched.V (i,ε*t)

theorem realized_small (d : ℝ) (hs : floorS d < sLow) (W : Window) :
    ∃ k M : ℝ, 0 < k ∧ 0 < M ∧ Small fun ε η => ∀ Y : ℝ → X d,
      Alternating W ε η Y → ∃ n, Realized k M ε η Y n := by
  obtain ⟨k,M,hk,hM,hw⟩ := weighted_small d hs W
  let N := max M (scaleBound d)
  refine ⟨k,N,hk,lt_max_of_lt_left hM,Plan.small_iff.mpr ?_⟩
  filter_upwards [positive_params,hw.ev,(slab_small (hs.trans band_order).le
    (by norm_num : (0:ℝ)<1/2) le_rfl).ev,visc_zero.eventually_lt_const one_pos]
    with z hz he hr hu Y hy
  have hc := hy.2.1
  have ha := hr _ (hy.invariant hz.1 hz.2)
  obtain ⟨n,hn⟩ := hc.fullProfile hz.1 hz.2
  refine ⟨n,hn,hc.1,hz.1,hz.2,hu.le,fun t => ?_,
    hn.edge_stretched hc.1 hz.1 hz.2 hk (fun t =>
      (ha.radius _ (hc.2 t).1).trans (le_max_right _ _)) (fun t => ?_)⟩
  · have h : electric Y t ∈ Icc (-2) 2 := ha.field _ (hc.2 t).1
    rw [F,abs_le]
    constructor <;> linarith only [h.1,h.2]
  have h := he _ hy _ (hc.2 t).1
  exact ⟨h.1,fun y hy => ⟨(h.2 _ hy).1,((h.2 _ hy).2).trans (le_max_left _ _)⟩⟩

namespace Realized
variable (h : Realized k M ε η Y n)
include h

theorem indices (t : ℝ) : ∃ i : Stretched.Index k M,
    edgeSlope d n t = Stretched.V i ∧ edgePressure d n t = Stretched.pressureFamily i := by
  obtain ⟨u,hu⟩ := h.representation
  refine ⟨(u,ε*t),hu t,?_⟩
  ext x
  rw [edgePressure,hu t]
  rfl

theorem slope_range (t x : ℝ) : edgeSlope d n t x ∈ Icc k M := by
  obtain ⟨i,hi,_⟩ := h.indices t
  rw [hi]
  exact Stretched.V_range i x

theorem pressure_range (hk : 0 < k) (t x : ℝ) :
    edgePressure d n t x ∈ Icc M⁻¹ k⁻¹ := by
  have hh := h.slope_range t x
  rw [edgePressure]
  exact ⟨inv_anti₀ (hk.trans_le hh.1) hh.2,inv_anti₀ hk hh.1⟩

theorem rate_range (hk : 0 < k) (ht : 0 < T) (hp : Function.Periodic Y T) :
    edgeRate ε Y T ∈ Icc M⁻¹ k⁻¹ := by
  have hh : Continuous (fun t => edgePressure d n t 0) :=
    Profile.timeSlice h.profile.edge_pressure_smooth.continuous 0
  exact period_range ht hh (h.profile.edge_mean h.classical h.visc h.relax ht hp 0)
    (fun t => h.pressure_range hk t 0)

end Realized
end Edge
end PeriodicFronts

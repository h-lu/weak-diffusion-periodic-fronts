module
public import Solutions.HighCaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A shorter diagonal remainder past the eighth decile
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem log_edge : log 66 ≤ 21/5 := by
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 33/32 by norm_num)
  rw [show (66:ℝ) = 33/32*2^6 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,Nat.cast_ofNat]
  linarith only [hh,Real.log_two_lt_d9]

theorem middle_distance (hx : x ∈ levels) (hu : x ≤ 97/100) :
    distance x ≤ 21/10 := by
  have hp := add_pos_of_pos_of_nonneg one_pos hx.1
  have hq := sub_pos.mpr hx.2
  have he := log_le_log (div_pos hp hq)
    (show (1+x)/(1-x) ≤ 66 from (div_le_iff₀ hq).mpr (by linarith only [hu]))
  rw [Reset.distance_log hx,← log_div hp.ne' hq.ne']
  linarith only [he,log_edge]

variable (h : Zone d f w)
include h

theorem Zone.sharp (hx : x ∈ Icc 0 (f.z sLow)) :
    diag (f.z sLow) x ≤ distance (f.z sLow)/4+1/60 := by
  have hz := h.valid.level low_band
  rcases le_total x (4/5) with he|he
  · linarith only [short_diag hz h.positive hx he,h.far]
  have hi := tail_linear hz (shorter hz hx)
  have hp := add_pos_of_pos_of_nonneg one_pos hx.1
  rcases le_total x (97/100) with hy|hy
  · have hv : 2/(1+x) ≤ 10/9 := (div_le_iff₀ hp).mpr (by linarith only [he])
    have hh := ObservationRate.diagonal hz h.positive hx (3/8)
    rw [ObservationRate.square,firstCol] at hh
    linarith only [hi,hv,hh,h.far,middle_distance (shorter hz hx) hy]
  have hv : 2/(1+x) ≤ 61/60 := (div_le_iff₀ hp).mpr (by linarith only [hy])
  have hh := ObservationRate.diagonal hz h.positive hx (1/2)
  rw [ObservationRate.square] at hh
  linarith only [hi,hv,hh]

theorem Zone.sharp_caps (hp : 0 < H) (hh : distance (f.z sLow)/4+1/60 ≤ H^2)
    (hu : 14/25*H ≤ c) (ha : min (798/1000) c ≤ a) :
    ObservedCut.Global d f w a ∧ RationalResponse.Caps d f w a c := by
  refine cap_pair h.near h.valid h.speed h.regular hp ?_ ?_ hu ha
  · intro x hx
    exact (h.sharp ⟨(h.valid.level high_band).1.trans hx.1,hx.2⟩).trans hh
  have hx : f.z sHigh ≤ f.z sLow := by linarith only [h.high_short,h.crossing]
  linarith only [short_diag (h.valid.level low_band) h.positive
    ⟨(h.valid.level high_band).1,hx⟩ h.high_short,h.far,hh]

end HighZone

end PeriodicFronts

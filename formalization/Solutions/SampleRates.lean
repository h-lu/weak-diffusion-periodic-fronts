module
public import Solutions.Travel
public import Solutions.SlowBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The physical observation speed and the pressure along a sample
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M s τ : ℝ}

namespace Plan.Sample

def measuredP (A : Sample d) (y : ℝ) (i : ℕ) (t : ℝ) := inverseSlope (A.Q i) t y / B y
def speed (A : Sample d) (i : ℕ) := deriv (sensor (A.Y i))

namespace Legal
variable (h : A.Legal W)
include h

theorem obs_deriv (i : ℕ) (t : ℝ) :
    HasDerivAt (sensor (A.Y i)) (B (A.z i t)*F (electric (A.Y i) t)
      + 2*A.ε i*inverseSlope (A.Q i) t (A.z i t)) t :=
  ((h.2 i).2.2.2 t).2.2.2.2.2.2.2.2.1

theorem speed_eq (i : ℕ) (t : ℝ) : A.speed i t =
    B (A.z i t)*F (electric (A.Y i) t)+2*A.ε i*inverseSlope (A.Q i) t (A.z i t) :=
  (h.obs_deriv i t).deriv

theorem obs_speed (i : ℕ) (t : ℝ) : HasDerivAt (sensor (A.Y i)) (A.speed i t) t :=
  (h.obs_deriv i t).differentiableAt.hasDerivAt

theorem p_cont (i : ℕ) {z : ℝ → ℝ} (hz : Continuous z) (hm : ∀ t, z t ∈ levels) :
    Continuous (fun t => inverseSlope (A.Q i) t (z t)) := by
  obtain ⟨n,hn⟩ := h.profile i
  have hc := (h.2 i).1.2.1
  have hK := (h.2 i).1.invariant (h.1.1 i).1 (h.1.1 i).2
  have he (t : ℝ) : inverseSlope (A.Q i) t (z t) = stateP (A.Y i t) (z t) := by
    have ht := levels_open (hm t)
    rw [inverseSlope,(h.2 i).2.derivative hn _ ht,stateP_eq _ ht]
  simp_rw [he]
  exact continuous_iff_continuousAt.mpr fun t => hK.stateP_tendsto (hc.2 t).1
    (Eventually.of_forall fun a => (hc.2 a).1)
    ((continuousOn_univ.mp hc.1.1).tendsto _) (hz.tendsto _)

theorem measured_cont (i : ℕ) (hy : y ∈ levels) : Continuous (A.measuredP y i) :=
  (h.p_cont i continuous_const (fun _ => hy)).div_const _

theorem speed_cont (i : ℕ) : Continuous (A.speed i) := by
  have hh := (h.2 i).2
  have he := (stateField_cont d).comp (continuousOn_univ.mp (h.2 i).1.2.1.1.1)
  rw [show A.speed i = _ from funext (h.speed_eq i)]
  exact ((B_cont.comp hh.2.1).mul (continuous_const.mul he)).add
    (continuous_const.mul (h.p_cont i hh.2.1 (fun t => (hh.2.2 t).2.2.1)))

theorem slab (hs : floorS d < sLow) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1/2) :
    ∀ᶠ i in atTop, Slab (closure (range (A.Y i))) ρ := by
  filter_upwards [(slab_small (hs.trans band_order).le hp hr).along h.1] with i hi
  exact hi _ ((h.2 i).1.invariant (h.1.1 i).1 (h.1.1 i).2)

theorem band_limit (hs : floorS d < sLow) {t : ℕ → ℝ}
    (hv : Tendsto (fun i => sensor (A.Y i) (t i)) atTop (𝓝 s)) : s ∈ band := by
  have he (δ : ℝ) (hδ : 0 < δ) : s ∈ Icc (sLow-δ) (sHigh+δ) := by
    have ht : 0 < min (δ/20) (1/2) := by positivity
    apply isClosed_Icc.mem_of_tendsto hv
    filter_upwards [h.slab hs ht (min_le_right _ _)] with i hi
    have hb := hi.sensor _ ((h.2 i).1.2.1.2 (t i)).1
    exact Icc_subset_Icc (by linarith [min_le_left (δ/20) (1/2:ℝ)])
      (by linarith [min_le_left (δ/20) (1/2:ℝ)]) hb
  constructor
  · by_contra! hh
    linarith [(he _ (half_pos (sub_pos.mpr hh))).1]
  by_contra! hh
  linarith [(he _ (half_pos (sub_pos.mpr hh))).2]

end Legal
end Plan.Sample


namespace SampleLimit
variable (h : SampleLimit A W k M G)
include h

theorem pos : 0 < k := ((h.readout 0).read _ low_band).pos

theorem pressure : ∀ᶠ i in atTop, ∀ t, k ≤ B (A.z i t) ∧
    ∀ y ∈ levels, A.measuredP y i t ∈ Ioc (0:ℝ) (1/k) ∧
      inverseSlope (A.Q i) t y ∈ Ioc (0:ℝ) (1/k) := by
  filter_upwards [h.actual] with i hi t
  refine ⟨(hi t).cut,fun y hy => ?_⟩
  have hb := ((hi t).slope y hy).1
  rw [centered,sub_add_cancel] at hb
  have hp := h.pos.trans_le hb
  have hz := B_pos (levels_open hy)
  have hv := pos_of_mul_pos_right hp hz.le
  rw [Sample.measuredP,inverseSlope,div_eq_mul_inv _ (B y)]
  have ha : k ≤ Plan.slope (A.Q i) t y := hb.trans (mul_le_of_le_one_left hv.le (B_le_one _))
  rw [show 1 / Plan.slope (A.Q i) t y * (B y)⁻¹ = 1 / (B y * Plan.slope (A.Q i) t y) by
    field_simp]
  exact ⟨⟨one_div_pos.mpr hp,one_div_le_one_div_of_le h.pos hb⟩,
    one_div_pos.mpr hv,one_div_le_one_div_of_le h.pos ha⟩

theorem correction : ∀ᶠ i in atTop, ∀ t,
    2*A.ε i*inverseSlope (A.Q i) t (A.z i t) ∈ Icc 0 (k/10) := by
  have hk := h.pos
  have ht := h.legal.1.2.1.eventually (gt_mem_nhds (by positivity : 0 < k^2/20))
  filter_upwards [h.pressure,ht] with i hi he t
  have hi' := ((hi t).2 _ (((h.legal.2 i).2.2.2 t).2.2.1)).2
  have hp := (h.legal.1.1 i).1
  refine ⟨mul_nonneg (by positivity) hi'.1.le,
    (mul_le_mul_of_nonneg_left hi'.2 (by positivity : 0 ≤ 2*A.ε i)).trans ?_⟩
  field_simp
  linarith

theorem rates (hs : floorS d < sLow) :
    ∀ᶠ i in atTop, ∀ t, |A.speed i t| ≤ 15 ∧
      (electric (A.Y i) t ≤ -(1/10) → A.speed i t ≤ -(k/2)) ∧
      (1/10 ≤ electric (A.Y i) t → k/2 ≤ A.speed i t) := by
  filter_upwards [h.correction,h.pressure,h.legal.slab hs
    (by norm_num : (0:ℝ)<1/2) le_rfl] with i hc hi hl t
  have he : electric (A.Y i) t ∈ Icc (-2) 2 := hl.field _ ((h.legal.2 i).1.2.1.2 t).1
  have hb := (hi t).1
  have hu := B_le_one (A.z i t)
  have hv := (h.pos.trans_le hb).le
  rw [h.legal.speed_eq,F]
  obtain ⟨hc₁,hc₂⟩ := hc t
  refine ⟨abs_le.mpr ⟨?_,?_⟩,fun hx => ?_,fun hx => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left he.1 hv,hc₁,hu]
  · linarith only [mul_le_mul_of_nonneg_left he.2 hv,hc₂,hu,hb]
  · linarith only [mul_le_mul_of_nonneg_left hx hv,hc₂,hb,h.pos]
  linarith only [mul_le_mul_of_nonneg_left hx hv,hc₁,hb,h.pos]

end SampleLimit
end PeriodicFronts

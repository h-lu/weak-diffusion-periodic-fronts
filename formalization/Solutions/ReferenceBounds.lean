module
public import Solutions.PositionLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform reference data for the two physical positions of the observation point
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {W : Window} {ℓ r : ℝ}

theorem Plan.Alternating.invariant (ha : Alternating W ε η Y) (hε : 0 < ε) (hη : 0 < η) :
    Invariant ε η (closure (range Y)) := by
  refine ⟨hε,hη,ha.1,fun p hp => ?_⟩
  obtain ⟨Z,hc,he,_⟩ := ha.2.2.2 p hp
  exact ⟨Z,hc,he⟩

theorem low_above_two : 2 < sLow := by
  have h₁ : 3 < √10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hp : 0 < √10 := by positivity
  rw [fold_values.1]
  field_simp
  linarith

theorem band_small (hs : floorS d < sLow) (hr : 0 < r) :
    ∃ ℓ : ℝ, 2 < ℓ ∧ sLow-ℓ < r ∧ Small fun ε η => ∀ K : Set (X d),
      Invariant ε η K → InteriorBand ℓ K ∧ ∀ p ∈ K, stateField p ∈ Icc (-2) 2 := by
  let a := min (min (sLow-2) r) (min (4-sHigh) ((sLow-floorS d)/2))
  have ha : 0 < a := lt_min (lt_min (sub_pos.mpr low_above_two) hr)
    (lt_min (sub_pos.mpr high_bound) (half_pos (sub_pos.mpr hs)))
  have h₀ : a ≤ min (sLow-2) r := min_le_left _ _
  have h₁ : a ≤ min (4-sHigh) ((sLow-floorS d)/2) := min_le_right _ _
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₀
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₁
  refine ⟨sLow-20*(a/40),by linarith,by linarith,?_⟩
  apply (slab_small (hs.trans band_order).le (by positivity : 0 < a/40)
    (by linarith [band_order,high_bound])).imp
  intro ε η _ _ he K h
  have hh := he _ h
  refine ⟨⟨hs,by linarith,fun p hp => ⟨(hh.sensor _ hp).1,?_⟩,hh.radius⟩,hh.field⟩
  exact (hh.sensor _ hp).2.trans (by linarith)

structure Reference (d : ℝ) where
  threshold : ℝ
  edge : ℝ
  gap : ℝ
  cap : ℝ
  edge_mem : edge ∈ levels
  gap_pos : 0 < gap
  cap_pos : 0 < cap

namespace Reference
variable (R : Reference d)

def domain := Icc 0 R.edge

theorem subset : R.domain ⊆ levels :=
  fun _ hz => ⟨hz.1,hz.2.trans_lt R.edge_mem.2⟩

theorem zero : 0 ∈ R.domain := left_mem_Icc.mpr R.edge_mem.1

structure Controls (K : Set (X d)) : Prop where
  band : InteriorBand R.threshold K
  lower : ∀ p ∈ K, ∀ z ∈ R.domain, relativeLevel R.threshold p z + R.gap ≤ stateV p 0
  maximum : ∀ p ∈ K, ∀ z ∈ R.domain,
    IsMaxOn (relativeLevel R.threshold p) R.domain z →
    0 ≤ relativeLevel R.threshold p z ∧ pressureRatio p z ≤ R.cap

end Reference

theorem radius_sensor (p : X 0) : stateR p = stateSensor p := by
  simp [stateR,cumulative,stateSensor,anchored]
  ring

theorem reference_centre (W : Window) (hs : floorS 0 < sLow) :
    ∃ R : Reference 0, Small fun ε η => ∀ Y : ℝ → X 0,
      Alternating W ε η Y → R.Controls (closure (range Y)) := by
  obtain ⟨ℓ,hl,_,ha⟩ := band_small hs one_pos
  let R : Reference 0 := ⟨ℓ,0,ℓ-2,1/(ℓ-2),zero_level,sub_pos.mpr hl,
    one_div_pos.mpr (sub_pos.mpr hl)⟩
  refine ⟨R,ha.imp (fun ε η hε hη h Y hy => ?_)⟩
  have hK := hy.invariant hε hη
  have hb := (h _ hK).1
  have hr (p : X 0) (hp : p ∈ closure (range Y)) : stateR p ≤ 4 :=
    (radius_sensor p).le.trans (hb.sensor _ hp).2
  have he (p : X 0) (hp : p ∈ closure (range Y)) :
      relativeLevel ℓ p 0 = stateR p-ℓ := by
    have hf := hK.front hp
    simp [relativeLevel,hf.state_cost,hf.cost_zero,hf.radius_eq,B,floorS]
  have hz (z : ℝ) (hz : z ∈ R.domain) : z = 0 := le_antisymm hz.2 hz.1
  refine ⟨hb,fun p hp z h' => ?_,fun p hp z h' _ => ?_⟩
  · rw [hz _ h']
    change relativeLevel ℓ p 0 + (ℓ-2) ≤ _
    linarith only [he _ hp,hK.centre_lower hr hp]
  rw [hz _ h']
  change 0 ≤ relativeLevel ℓ p 0 ∧ pressureRatio p 0 ≤ 1/(ℓ-2)
  have hv := (hb.sensor p hp).1
  rw [← radius_sensor] at hv
  rw [he _ hp,pressureRatio,stateP_eq _ (levels_open zero_level),show B 0 = 1 by norm_num [B],div_one]
  exact ⟨sub_nonneg.mpr hv,one_div_le_one_div_of_le (sub_pos.mpr hl)
    (by linarith only [hK.centre_lower hr hp,hv])⟩


theorem reference_exists (d : ℝ) (hs : floorS d < sLow) (W : Window) :
    ∃ R : Reference d, Small fun ε η => ∀ Y : ℝ → X d,
      Alternating W ε η Y → R.Controls (closure (range Y)) := by
  by_cases hd : d = 0
  · subst d
    exact reference_centre W hs
  have hl := W.pos.trans_le W.ordered
  obtain ⟨w⟩ := PositionBarrier.exists_barrier hs hd (by positivity : 0 < 2*W.long)
  have hr := w.posR
  obtain ⟨ℓ,_,hℓ,ha⟩ := band_small hs (by positivity : 0 < w.r/3)
  let R : Reference d := ⟨ℓ,innerEdge d,w.r,referenceCap d,Ioo_subset_Ico_self (inner_mem hs),
    hr,referenceCap_pos hs hd⟩
  refine ⟨R,Plan.small_iff.mpr ?_⟩
  filter_upwards [positive_params,ha.ev,(w.valid_small hd).ev,
    (W.small (w.r/3) (by positivity)).ev,visc_zero.eventually_lt_const
      (by positivity : 0 < w.r/12)] with p hp hh he hw hv Y hy
  have h := hy.invariant hp.1 hp.2
  obtain ⟨hb,hf⟩ := hh _ h
  refine ⟨hb,fun q hq z hz => ?_,fun q hq z hz hm =>
    ⟨hb.rel_max_nn h hq hm,hb.reference_pressure h hd hq hz hm⟩⟩
  obtain ⟨Z,hc,rfl,hz'⟩ := hy.2.2.2 q hq
  obtain ⟨v,hv⟩ := hz'.chain (ℓ := ℓ) (r := w.r) h hc hf (by linarith only [hw.2,hv,hℓ])
  exact w.slope_lower h hb hd he hc hv 0 hz

end PeriodicFronts

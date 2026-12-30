module
public import Solutions.GateRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform bound on residence in either outer region

The outward offset is fixed independently of the parameters. Its
strictly decreasing mass supplies the left estimate even when the
feedback observes the largest slope, at the centre.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η r γ a : ℝ} {K : Set (X d)} {Y : ℝ → X d}

def legTime (d γ : ℝ) := 200 / separation d γ

theorem legTime_pos (d : ℝ) (hγ : 0 < γ) : 0 < legTime d γ :=
  div_pos (by norm_num) (separation_pos d hγ)

theorem legTime_rate (d : ℝ) (hγ : 0 < γ) (a : ℝ) :
    separation d γ / 10 * (a + legTime d γ - a) = 20 := by
  have hp := separation_pos d hγ
  rw [add_sub_cancel_left,legTime]
  field_simp
  ring

theorem Invariant.buffer (h : Invariant ε η K) (hne : K.Nonempty) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ p ∈ K, floorS d + 8*γ ≤ stateSensor p := by
  obtain ⟨p,hp,hm⟩ := h.compact.exists_isMinOn hne (stateSensor_cont _).continuousOn
  exact ⟨(stateSensor p-floorS d)/8,div_pos (sub_pos.mpr (h.floor_lt hp)) (by norm_num),
    fun q hq => le_trans (by linarith : floorS d+8*((stateSensor p-floorS d)/8)
      ≤ stateSensor p) (hm hq)⟩

theorem separation_le {b : ℝ} (hh : γ ≤ 10*scaleBound d*b) :
    separation d γ ≤ b := by
  rw [separation,div_le_iff₀ (mul_pos (by norm_num) (scale_pos d)),mul_comm b]
  exact hh

theorem Invariant.left_time (h : Invariant ε η K) (hs : Slab K r) (hr : DoorSize r)
    (hγ : 0 < γ) (hb : ∀ p ∈ K, floorS d + 8*γ ≤ stateSensor p)
    (hε : 4*ε < γ*separation d γ) (hy : CompleteIn ε η K Y) (a : ℝ) :
    ∃ t ∈ Icc a (a + legTime d γ), -(1/10) < electric Y t := by
  by_contra! he
  have hh := div_pos (separation_pos d hγ) (by norm_num : (0:ℝ)<10)
  have hu := lt_add_of_pos_right a (legTime_pos d hγ)
  have hv := fun t => h.offset_deriv hy t hγ.le (by positivity) hs.radius
  obtain ⟨n,hn⟩ := hy.fullProfile h.visc h.relax
  have h₁ (t : ℝ) : floorS d+γ ≤ offsetSensor γ (Y t) := by
    have hu : floorS d+8*γ ≤ sensor Y t := hb _ (hy.2 t).1
    linarith only [hu,hγ,(hn.offset_gap hγ.le t).1]
  have hc : Continuous (offsetSensor γ ∘ Y) := continuous_iff_continuousAt.mpr fun t =>
    (hn.offset_rate hy.1 h.visc h.relax γ t).continuousAt
  have hi := rate_upper hu hc.continuousOn (H := -(separation d γ/10)) (by
    intro t ht
    obtain ⟨b,P,hb',hg,_,hP,hd⟩ := hv t
    have hk : separation d γ ≤ b := separation_le (by linarith only [h₁ t,hg])
    have hp : P < separation d γ/2 := by
      refine hP.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
      linarith only [hε,mul_nonneg (abs_nonneg d) (separation_pos d hγ).le]
    refine ⟨_,hd,?_⟩
    unfold F
    linarith only [hp,hk,hh,mul_le_mul_of_nonneg_left (he _ (Ioo_subset_Icc_self ht)) hb'.1.le])
  have hm : sensor Y a ≤ sHigh+20*r := (hs.sensor _ (hy.2 a).1).2
  simp only [Function.comp_apply,neg_mul,legTime_rate d hγ] at hi
  linarith only [hi,h₁ (a+legTime d γ),hm,(hn.offset_gap hγ.le a).2,hr.small,
    hγ,high_bound,floor_nn d]

theorem Invariant.right_time (h : Invariant ε η K) (hs : Slab K r) (hr : DoorSize r)
    (hγ : 0 < γ) (hb : ∀ p ∈ K, floorS d + 8*γ ≤ stateSensor p)
    (hy : CompleteIn ε η K Y) (a : ℝ) :
    ∃ t ∈ Icc a (a + legTime d γ), electric Y t < 1/10 := by
  by_contra! he
  have hu := lt_add_of_pos_right a (legTime_pos d hγ)
  obtain ⟨n,hn⟩ := hy.fullProfile h.visc h.relax
  have hi := rate_lower hu hy.1.sensor_cont.continuousOn (H := separation d γ/10) (by
    intro t ht
    let z := crossLevel d n t
    have h₁ : floorS d+8*γ ≤ sensor Y t := hb _ (hy.2 t).1
    have hk : separation d γ ≤ B z := separation_le
      (by linarith only [h₁,hγ,h.sensor_sep hs.radius (hy.2 t).1 hn])
    have hp : 0 < inverseSlope (quantile d n) t z :=
      one_div_pos.mpr (hn.slope_pos t (levels_open (hn.cross_mem t)))
    refine ⟨_,hn.sensor_rate hy.1 h.visc h.relax t,?_⟩
    have hv := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) h.visc) hp
    have hw := mul_le_mul_of_nonneg_left (he _ (Ioo_subset_Icc_self ht))
      (B_pos (levels_open (hn.cross_mem t))).le
    unfold F
    unfold z at *
    linarith only [hw,hk,hv,separation_pos d hγ])
  rw [legTime_rate d hγ] at hi
  have hm : sensor Y (a+legTime d γ) ≤ sHigh+20*r := (hs.sensor _ (hy.2 _).1).2
  have h₁ : 0 ≤ sensor Y a := observation_nonneg _
  linarith only [hi,hm,h₁,high_bound,hr.small]

end PeriodicFronts

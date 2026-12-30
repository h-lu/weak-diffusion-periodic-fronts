module
public import Solutions.HighExcursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform excursion bounds, including the lower barrier

All bounds apply to every compact set of complete rigid solutions.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η E s b P ρ : ℝ} {K : Set (X d)} {p : X d} {Y : ℝ → X d}

theorem Invariant.electric_lower (h : Invariant ε η K)
    (hs : ∀ p ∈ K, stateSensor p ≤ 24) (hp : p ∈ K) : -2 ≤ stateField p := by
  obtain ⟨m,hm,_,_,hmin,_,he,_⟩ := h.field_range ⟨p,hp⟩
  refine le_trans ?_ (hmin hp)
  by_contra! hc
  have hl : -2 ≤ eL := by linarith [el_bound.1]
  have hh := R_left (hc.le.trans hl) hl hc
  rw [he] at hh
  have hu : 24 < R (-2) := by norm_num [R]
  exact hh.not_ge ((hs m hm).trans hu.le)

theorem lower_tilt_positive (hρ : 0 < ρ) (hη : 0 < η) (hη' : 500*η < ρ^2)
    (hE : -2 ≤ E) (hs : s+ρ ≤ sLow) (hb : b ∈ Ioc (0:ℝ) 1) (hp : 0 < P) :
    0 < b*F E+P+ρ*(2*max (eR-E) 0*(beta*(R E-s)/η)) := by
  rcases le_total 0 E with he|he
  · have h₁ : 0 ≤ ρ*(2*max (eR-E) 0*(beta*(R E-s)/η)) := by
      rcases le_total eR E with hl|hl
      · rw [max_eq_right (sub_nonpos.mpr hl)]
        simp
      have h₂ := low_le_R hl
      have h₃ : 0 ≤ R E - s := by linarith
      unfold beta
      positivity
    have := hb.1
    unfold F
    positivity
  have hs' : ρ ≤ R E-s := by linarith [low_le_R (he.trans outer_signs.2.le)]
  have h₁ := fast_tilt hρ hη hη' hs' (w := 2*max (eR-E) 0)
    (by linarith [er_bound.1,le_max_left (eR-E) 0])
  unfold F
  linarith only [h₁,hp,hb.2,mul_le_mul_of_nonneg_left hE hb.1.le]

def lowerTilt (ρ : ℝ) (p : X d) :=
  stateSensor p - ρ*(max (eR - stateField p) 0)^2

theorem Plan.CompleteIn.sensor_rate (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η)
    (t : ℝ) : ∃ b P : ℝ, b ∈ Ioc (0:ℝ) 1 ∧ 0 < P ∧
    HasDerivAt (sensor Y) (b*F (electric Y t)+P) t := by
  obtain ⟨n,hn⟩ := h.fullProfile hε hη
  have hd := hn.sensor_rate h.1 hε hη t
  exact ⟨_,_,⟨B_pos (levels_open (hn.cross_mem t)),sub_le_self _ (sq_nonneg _)⟩,
    mul_pos (by positivity) (one_div_pos.mpr (hn.slope_pos _ (levels_open (hn.cross_mem t)))),hd⟩

theorem Invariant.lower_slab (h : Invariant ε η K) (hρ : 0 < ρ)
    (hη : 500*η < ρ^2) (hl : ∀ p ∈ K, -2 ≤ stateField p) (hp : p ∈ K) :
    sLow - 20*ρ ≤ stateSensor p := by
  by_contra! he
  have ht : Continuous (lowerTilt ρ (d := d)) := (stateSensor_cont d).sub (continuous_const.mul
    (((continuous_const.sub (stateField_cont _)).max continuous_const).pow 2))
  obtain ⟨q,hq,hm⟩ := h.compact.exists_isMinOn ⟨p,hp⟩ ht.continuousOn
  have he' : lowerTilt ρ q ≤ stateSensor p :=
    (hm hp).trans (sub_le_self _ (mul_nonneg hρ.le (sq_nonneg _)))
  have hu : max (eR-stateField q) 0 ≤ 3 :=
    max_le (by linarith [hl q hq,er_bound.2]) (by norm_num)
  have hs : stateSensor q+ρ ≤ sLow := by
    unfold lowerTilt at he'
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hu 2) hρ.le]
  obtain ⟨Y,hy,rfl⟩ := h.through _ hq
  obtain ⟨b,P,hb,hP,hd⟩ := hy.sensor_rate h.visc h.relax 0
  have hn := lower_tilt_positive hρ h.relax hη (hl _ hq) hs hb hP
  have hh : IsLocalMin (lowerTilt ρ ∘ Y) 0 :=
    Eventually.of_forall fun t => hm (hy.2 t).1
  have hv := ((cut_square _).comp 0 ((hy.1.field_deriv 0).const_sub eR)).const_mul ρ
  apply hn.ne'
  refine hh.hasDerivAt_eq_zero ((hd.fun_sub hv).congr_deriv ?_)
  change _ = b * F (electric Y 0) + P + ρ * (2 * max (eR - electric Y 0) 0 *
    (beta * (R (electric Y 0) - sensor Y 0) / η))
  ring

structure Slab (K : Set (X d)) (ρ : ℝ) : Prop where
  field : ∀ q ∈ K, stateField q ∈ Icc (-2) 2
  sensor : ∀ q ∈ K, stateSensor q ∈ Icc (sLow-20*ρ) (sHigh+20*ρ)
  radius : ∀ q ∈ K, stateR q ≤ scaleBound d

theorem Invariant.slab (h : Invariant ε η K) (hS : floorS d ≤ sHigh)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hε : 4*ε < ρ*separation d ρ)
    (hη : 500*η < ρ^2) : Slab K ρ := by
  have hu (p : X d) (hp : p ∈ K) : stateSensor p ≤ sHigh+20*ρ :=
    (h.upper_slab hρ (by linarith) hε hη hp).trans_eq (by rw [max_eq_left hS])
  have hl : ∀ p ∈ K, -2 ≤ stateField p := fun _ hp => h.electric_lower
    (fun q hq => by linarith [hu q hq,high_bound]) hp
  refine ⟨fun p hp => ⟨hl _ hp,h.electric_upper hp⟩,fun p hp =>
    ⟨h.lower_slab hρ hη hl hp,hu _ hp⟩,fun p hp => ?_⟩
  unfold scaleBound
  linarith [h.radius_bound hp,hu p hp,high_bound,floor_nn d]

end PeriodicFronts

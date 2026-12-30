module
public import Solutions.PassView
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform readouts on a pair of independent windows
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

/-- Estimates at every physical time, including both endpoints of every leg. -/
structure Frame (k K ε η : ℝ) (P : Leg d) : Prop where
  electric_deriv : ∀ t, HasDerivAt (electric P.Y) (beta*(R (electric P.Y t)-sensor P.Y t)/η) t
  sensor_deriv : ∀ t, HasDerivAt (sensor P.Y)
    (B (P.z t)*F (electric P.Y t)+2*ε*inverseSlope P.Q t (P.z t)) t
  electric_bound : ∀ t, |electric P.Y t| ≤ 2
  sensor_bound : ∀ t, |sensor P.Y t| ≤ 14
  read : ∀ t, View d k K (centered P.Q t) (sensor P.Y t) (shift P.Q t) (P.z t)

theorem Frame.weaken (a : Frame k K ε η P) (hp : 0 < m) (hl : m ≤ k) (hu : K ≤ L) :
    Frame m L ε η P :=
  ⟨a.electric_deriv,a.sensor_deriv,a.electric_bound,a.sensor_bound,
    fun t => (a.read t).weaken hp hl hu⟩

theorem stretched_first {U : Positions} (he : 0 < ε)
    (hg : Mix.Smooth (centered U t))
    (hb : ∀ τ ξ, |iteratedDeriv 1 (rescaled ε U τ) ξ| ≤ C) (hx : x ∈ openLevels) :
    |Mix.dx (Mix.density (centered U t)) x| ≤ C := by
  have hu := hb (t*ε) (artanh x)
  rw [iteratedDeriv_one,show rescaled ε U (t*ε) =
      (fun ξ => Mix.density (centered U t) (tanh ξ)) by
    ext ξ
    rw [rescaled,mul_div_cancel_right₀ _ he.ne']
    rfl] at hu
  have hs : Mix.Smooth (Mix.density (centered U t)) := Mix.B_smooth.mul hg
  rwa [Mix.dx_tanh hs,tanh_artanh hx] at hu

def Fits (d : ℝ) (W : Window) (k K ε η : ℝ) : Prop :=
  ∀ P : Leg d, Alternating W ε η P.Y → InverseFlow ε P.Y P.Q P.z → Frame k K ε η P

theorem fit_one (hs : floorS d < sLow) (W : Window) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ Small (Fits d W k K) := by
  obtain ⟨k,M,hk,hM,hw⟩ := weighted_small d hs W
  obtain ⟨_,_,C,_,_,_,hc⟩ := spatial_goal d hs W
  let L := max M (scaleBound d)
  refine ⟨k,max L (C 1),hk,lt_max_of_lt_left (lt_max_of_lt_left hM),small_iff.mpr ?_⟩
  filter_upwards [positive_params,hw.ev,hc.ev,(slab_small (hs.trans band_order).le
    (by norm_num : (0:ℝ)<1/2) le_rfl).ev] with p hp h₁ h₂ h₃ P ha hv
  have hK := ha.invariant hp.1 hp.2
  have hu := h₃ _ hK
  have hcu := ha.2.1
  obtain ⟨n,hn⟩ := hcu.fullProfile hp.1 hp.2
  refine ⟨hcu.1.field_deriv,fun t => (hv.2.2 t).2.2.2.2.2.2.2.2.1,
    fun t => abs_le.mpr (hu.field _ (hcu.2 t).1),fun t => ?_,fun t => ?_⟩
  · have hl : 0 ≤ floorS d := mul_nonneg (by norm_num) (le_max_right _ _)
    have he : sensor P.Y t ∈ Icc (sLow-20*(1/2)) (sHigh+20*(1/2)) :=
      hu.sensor _ (hcu.2 t).1
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2,hl,hs,high_bound]
  have hr := hv.reading hn hcu hK hk hu.radius (h₁ _ ha _ (hcu.2 t).1)
  let hs' : RegularSlope (centered P.Q t) :=
    ⟨hv.centered_smooth hn t,fun _ hy => hv.centered_even hn _ hy,
      fun _ hx _ hy hxy => sub_le_sub ((hv.2.2 _).2.1 hx hy hxy) le_rfl⟩
  have hd : Reading d k (max L (C 1)) (centered P.Q t) (sensor P.Y t)
      (shift P.Q t) (P.z t) :=
    ⟨hk,⟨hr.radius.1,hr.radius.2.trans (le_max_left _ _)⟩,hr.level,hr.cut,
      fun _ hx => ⟨(hr.slope _ hx).1,(hr.slope _ hx).2.trans (le_max_left _ _)⟩,
      hr.tail,hr.crossing,hr.observation⟩
  refine ⟨hd,hs',fun _ hx => (stretched_first hp.1 hs'.smooth (C := C 1) ?_ hx).trans
    (le_max_right _ _)⟩
  intro τ ξ
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((h₂ _ ha _ _ hv).2 1 τ ξ)

theorem fit_both (hs : floorS d < sLow) (W V : Window) :
    ∃ k K : ℝ, 0 < k ∧ k ≤ 1 ∧ 0 < K ∧ Small fun ε η =>
      Fits d W k K ε η ∧ Fits d V k K ε η := by
  obtain ⟨k,K,hk,hK,h₁⟩ := fit_one hs W
  obtain ⟨m,L,hm,_,h₂⟩ := fit_one hs V
  have hp := lt_min one_pos (lt_min hk hm)
  refine ⟨_,max K L,hp,min_le_left _ _,lt_max_of_lt_left hK,small_iff.mpr ?_⟩
  filter_upwards [h₁.ev,h₂.ev] with p hs ht
  exact ⟨fun _ ha hv => (hs _ ha hv).weaken hp
    ((min_le_right _ _).trans (min_le_left _ _)) (le_max_left _ _),
    fun _ ha hv => (ht _ ha hv).weaken hp
      ((min_le_right _ _).trans (min_le_right _ _)) (le_max_right _ _)⟩

end Passage

end PeriodicFronts

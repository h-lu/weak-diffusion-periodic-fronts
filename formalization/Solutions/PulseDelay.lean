module
public import Solutions.PulseInward
public import Solutions.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Linear delay time for a deficit of any sufficiently small amplitude
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {Q : ℝ → D d} {a S C H m L r T : ℝ}

theorem exp_cut (x b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ s : ℝ in atTop, Real.exp (x-a*s) ≤ b := by
  filter_upwards [eventually_ge_atTop ((x-Real.log b)/a)] with s hs
  have he := (div_le_iff₀ ha).mp hs
  exact (Real.exp_le_exp.mpr (show x-a*s ≤ Real.log b by linarith)).trans_eq
    (Real.exp_log hb)

theorem delay (hε : 0 < ε) (ha : 0 < a) (_hS : 0 < S) (hC : 0 < C) (hH : 0 < H) :
    ∃ K T : ℝ, 0 < K ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t →
      ∀ Q : ℝ → D d, ∀ n, Inward ε Q n a S C → ∀ m : ℝ, 0 < m →
      (∀ s : ℝ, 0 ≤ s → ∀ r : ℝ, -(H*m) ≤ missing (Q s) r) →
      (∀ r ∈ Icc S ((ε+C+1)*(1+t)), m ≤ missing (Q 0) r) →
        m/2 ≤ missing (Q t) K := by
  let b := 1/(4*(1+H))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨K,hK,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (exp_cut (a*(2*C+S)) b ha hb)).exists
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (exp_cut K b zero_lt_one hb))
  refine ⟨K,T,hK,(hT _ le_rfl).1,?_⟩
  intro t ht Q n hi m hm hh hm'
  have hp : 0 < t := (hT t ht).1
  have h₁ : Real.exp (a*(centre (Q t)+C+S)+ -a*K) ≤ b := by
    apply le_trans _ he
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hi.scale _ hp.le)).2 ha.le]
  have h₂ : Real.exp ((ε+C)*t-(ε+C+1)*(1+t)+1*K) ≤ b := by
    apply le_trans _ (hT t ht).2
    apply Real.exp_le_exp.mpr
    linarith only [hε,hC]
  have h₃ : (m+H*m)*b = m/4 := by
    unfold b
    have hq : 0 < 1+H := by positivity
    field_simp
  apply le_trans _ (hi.transfer hε hm (mul_nonneg hH.le hm.le) hh hm' hp.le K)
  unfold floorWall wall
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ m+H*m by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m+H*m by positivity)]

/-- Only this consequence of the upper estimate is used for sharpness.
It is stated at the fixed initial phase specified by the lower bound. -/
structure Tube (ε η : ℝ) (U : Evolution d) (Y : ℝ → X d) (n : ST) (M D ρ : ℝ) : Prop where
  visc : 0 < ε
  relax : 0 < η
  law : Dynamics ε η U
  periodic : RegularPeriodic ε η Y
  shape : FullProfile ε Y n
  bounds : Band Y n M
  factor : 0 < D
  size : 0 < ρ
  control : ∀ x : X d, dist x (Y 0) ≤ ρ → ∀ t : ℝ, 0 ≤ t →
    ∃ θ, dist (U (base x) t) (Y θ) ≤ D*dist x (Y 0) ∧
      dist (U (base x) t) (Y θ) ≤ tolerance ε M

variable {U : Evolution d} {M D ρ ν decayRate : ℝ}

theorem tube_of_local (hε : 0 < ε) (hη : 0 < η) (hU : Dynamics ε η U)
    (hY : RegularPeriodic ε η Y) (hc : 0 < C) (hv : 0 < ν) (hl : 0 < decayRate) (hr : 0 < ρ)
    (h : LocalBounds U Y C ν decayRate ρ) : ∃ n M r, Tube ε η U Y n M C r ∧ r ≤ ρ := by
  obtain ⟨n,hn⟩ := profile_of_periodic hε hη hY
  obtain ⟨M,hM⟩ := band_of_periodic hY hn
  refine ⟨n,M,min ρ (tolerance ε M/C),⟨hε,hη,hU,hY,hn,hM,hc,
    lt_min hr (div_pos (tolerance_pos hε hM.pos) hc),?_⟩,min_le_left _ _⟩
  intro x hx t ht
  obtain ⟨ha,hb⟩ := le_min_iff.mp hx
  obtain ⟨θ,he⟩ := hY.min_dist (U (base x) t)
  have hh := (he.le.trans ((h 0 x ha).1 t ht)).trans
    (mul_le_mul_of_nonneg_left (envelope_le_dist hv hl _ _ ht) hc.le)
  exact ⟨θ,hh,hh.trans ((le_div_iff₀' hc).mp hb)⟩

namespace Tube
variable (h : Tube ε η U Y n M D ρ)
include h

theorem actual (p : X d) (ht : 0 ≤ t) :
    U (base p) t = evolveX h.visc h.relax (base p) t := by
  rcases ht.eq_or_lt with h₀|h₀
  · rw [← h₀,evolveX_zero]
    exact ((h.law.1.1 _).1.2.2 p rfl).1
  exact wellPosed_unique h.law.1.1 h.visc h.relax _ h₀

theorem propagate (hp : dist p (Y 0) ≤ ρ) :
    Inward ε (evolveD h.visc h.relax (base p)) (evolveN h.visc h.relax (base p))
      (1/(2*M)) (M/tolerance ε M) (20*M) := by
  apply h.bounds.inward h.shape h.visc h.relax
  intro t ht
  obtain ⟨θ,_,hh⟩ := h.control _ hp _ ht
  rw [← h.actual p ht]
  exact ⟨θ,hh⟩

theorem lower (hp : dist p (Y 0) ≤ ρ) (ht : 0 ≤ t) (r : ℝ) :
    -(D*dist p (Y 0)) ≤ missing (evolveD h.visc h.relax (base p) t) r := by
  obtain ⟨θ,hh,_⟩ := h.control _ hp _ ht
  rw [h.actual p ht,dist_regular,evolveX_base_nonneg _ _ p ht] at hh
  have hi := missing_dist (evolveD h.visc h.relax (base p) t) (base (Y θ)) r
  rw [vanishes h.shape,sub_zero] at hi
  exact (abs_le.mp (hi.trans ((le_add_of_nonneg_right dist_nonneg).trans hh))).1

theorem distance_lower (ht : 0 < t) (hK : 0 < L)
    (hh : m/2 ≤ missing (evolveD h.visc h.relax (base p) t) L) :
    1/(8*L)*m ≤ distH (U (base p) t) Y := by
  rw [h.actual p ht.le]
  have hv := evolveN_ae h.visc h.relax (base p) ht
  rw [← evolveX_base h.visc h.relax _ ht] at hv hh
  have he := detect h.shape ((evolveN_smooth h.visc h.relax (base p) ht).of_le (by simp)) hv L hK
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [he,hh]

end Tube
end Pulse
end PeriodicFronts

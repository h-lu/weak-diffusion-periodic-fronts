module
public import Solutions.BarrierSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior contacts for the inverse position equation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem FullProfile.V_hasDeriv (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (stateV (Y t)) (deriv (stateV (Y t)) y) y := by
  have he : stateV (Y t) =ᶠ[𝓝 y] Plan.slope (quantile d n) t :=
    Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz => h.stateV_eq t hz
  rw [he.deriv_eq]
  exact ((h.slope_smooth t hy).differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq he

theorem FullProfile.Q_parabolic (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun s => stateQ (Y s) y) (y*F (electric Y t) +
      ε*(deriv (stateV (Y t)) y / stateV (Y t) y ^ 2)) t := by
  have he : stateV (Y t) =ᶠ[𝓝 y] Plan.slope (quantile d n) t :=
    Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz => h.stateV_eq t hz
  refine ((h.position_time t hy).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrFun (h.stateQ_eq s) y)
  have hd := ((hasDerivAt_const y (1:ℝ)).fun_div
    ((h.slope_smooth t hy).differentiableAt (by simp)).hasDerivAt (h.slope_pos t hy).ne').deriv
  unfold inverseSlope
  rw [hd,he.deriv_eq,h.stateV_eq _ hy]
  ring

def lossFactor (d : ℝ) := 4/levelCut d + 2

theorem lossFactor_pos (hs : floorS d < sLow) : 0 < lossFactor d := by
  have := levelCut_pos hs
  unfold lossFactor
  positivity

namespace PositionBarrier
variable {L u ℓ z a : ℝ} (w : PositionBarrier d L)

def loss (ℓ ε u x : ℝ) (p : X d) (z y : ℝ) :=
  y*relativeLevel ℓ p z+w.G y+ε*w.J u x y-stateQ p y

theorem loss_bound (h : Invariant ε η K) (hb : InteriorBand ℓ K) (he : w.Valid ε)
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hp : p ∈ K) (hz : z ∈ levels) (hy : y ∈ levels) :
    w.loss ℓ ε u x p z y ≤ lossFactor d*y := by
  have h₁ := mul_le_mul_of_nonneg_left (hb.rel_bound h hp hz) hy.1
  have h₂ := mul_le_mul_of_nonneg_right ((w.g_upper hy).trans (min_le_left _ _)) hy.1
  have h₃ := mul_le_mul_of_nonneg_right (he.small.trans (min_le_left _ _)) hy.1
  have h₄ : 0 ≤ stateQ p y := by rw [stateQ_front]; exact (h.front hp).Q_nn hy
  unfold loss lossFactor
  linarith only [h₁,h₂,h₃,h₄,w.G_upper hy,mul_le_mul_of_nonneg_left
    (w.J_bound hu hx hy.1) h.visc.le]

theorem loss_edge (h : Invariant ε η K) (hb : InteriorBand ℓ K) (hd : d ≠ 0)
    (he : w.Valid ε) (hu : 0 ≤ u) (hx : 0 ≤ x) (hp : p ∈ K)
    (hz : z ∈ Icc 0 (innerEdge d))
    (hm : IsMaxOn (relativeLevel ℓ p) (Icc 0 (innerEdge d)) z) :
    w.loss ℓ ε u x p z (innerEdge d) ≤ 0 := by
  have hy := Ioo_subset_Ico_self (inner_mem hb.floor)
  have h₁ := mul_le_mul_of_nonneg_right ((w.g_upper hy).trans (min_le_right _ _)) hy.1
  have h₂ := mul_le_mul_of_nonneg_right (he.small.trans (min_le_right _ _)) hy.1
  unfold loss
  linarith only [h₁,h₂,w.G_upper hy,mul_le_mul_of_nonneg_left (w.J_bound hu hx hy.1)
    h.visc.le,hb.reference_edge h hd hp hz hm,mul_le_of_le_one_right (abs_nonneg d)
      hy.2.le,abs_nonneg d]

theorem loss_space (hn : FullProfile ε Y n) (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hy : y ∈ openLevels) (hm : IsLocalMax (w.loss ℓ ε u x (Y t) z) y) :
    stateV (Y t) y = relativeLevel ℓ (Y t) z+w.g y+ε*w.J₁ u x y ∧
    y*w.k y+ε*(y*w.J₂ u x y) ≤ deriv (stateV (Y t)) y := by
  let r := relativeLevel ℓ (Y t) z
  let f := fun s => r+w.g s+ε*w.J₁ u x s-stateV (Y t) s
  have hf : ∀ᶠ s in 𝓝 y, HasDerivAt (w.loss ℓ ε u x (Y t) z) (f s) s := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
    have hd : HasDerivAt (stateQ (Y t)) (stateV (Y t) s) s := by
      rw [stateQ_front,stateV_front]
      exact (hn.front t).Q_deriv hs
    refine (((((hasDerivAt_id' s).mul_const r).fun_add (w.G_deriv s)).fun_add
      ((w.J_deriv hu hx s).const_mul ε)).fun_sub hd).congr_deriv ?_
    simp only [f,one_mul]
  have hd := (((w.g_deriv y).const_add r).fun_add
    ((w.J₁_deriv hu hx y).const_mul ε)).fun_sub (hn.V_hasDeriv t hy)
  obtain ⟨hv,hw⟩ := spatial_max_sign hm hf hd
  exact ⟨(sub_eq_zero.mp hv).symm,sub_nonpos.mp hw⟩

theorem loss_time (hn : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (ha : a ≤ t) (hy : y ∈ openLevels) (hz : z ∈ openLevels)
    (ℓ u : ℝ) :
    HasDerivAt (fun s => w.loss ℓ ε u (s-a) (Y s) z y)
      (-ε*(deriv (stateV (Y t)) y / stateV (Y t) y ^ 2 - 2*y*pressureRatio (Y t) z -
        w.Jt u (t-a) y)) t := by
  have hj := (w.J_time u (sub_nonneg.mpr ha) y).comp t ((hasDerivAt_id' t).sub_const a)
  refine (((((hn.relative_time hc hε hη t ℓ hz).const_mul y).add_const (w.G y)).fun_add
    (hj.const_mul ε)).fun_sub (hn.Q_parabolic t hy)).congr_deriv ?_
  ring

end PositionBarrier
end PeriodicFronts

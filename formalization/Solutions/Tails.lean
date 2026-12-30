module
public import Solutions.EdgeJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact two-ended physical tails with simultaneous control of the full spatial jet
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
variable {k M c L : ℝ}

def lowerConstant (M L : ℝ) :=
  min M⁻¹ (min (exp (-2*L)/2) (exp (-2*L)*(M⁻¹/2)))

def upperConstant (k M L : ℝ) :=
  max k⁻¹ (max (L/M⁻¹) (exp (2*L)))

def jetConstant (C : ℕ → ℝ) (L : ℝ) (j : ℕ) := C j * (4*exp (2*L))

theorem lower_positive (hM : 0 < M) (L : ℝ) : 0 < lowerConstant M L := by
  unfold lowerConstant
  exact lt_min (inv_pos.mpr hM) (lt_min (by positivity) (by positivity))

theorem upper_positive (hk : 0 < k) (M L : ℝ) : 0 < upperConstant k M L :=
  lt_max_of_lt_left (inv_pos.mpr hk)

theorem jet_positive {C : ℕ → ℝ} (hC : ∀ j, 0 < C j) (L : ℝ) (j : ℕ) :
    0 < jetConstant C L j :=
  mul_pos (hC _) (by positivity)

theorem jet_upper (h : Realized k M ε η Y n) (hl : Located d n c L)
    {C : ℕ → ℝ} (hC : ∀ j, 0 < C j)
    (hb : ∀ j (i : Slice k M) x,
      |iteratedDeriv (j+1) (i.n i.t) (Slice.Z i x)| +
        |iteratedDeriv j (fun y => deriv (fun s => i.n s y) i.t) (Slice.Z i x)| ≤
          C j*stretchWeight x)
    (t : ℝ) (j : ℕ) (x : ℝ) :
    |iteratedDeriv (j+1) (n t) x| +
      |iteratedDeriv j (fun y => deriv (fun a => n a y) t) x| ≤
        jetConstant C L j * exp (-2*c*|x-d|) := by
  let i : Slice k M := ⟨d,ε,η,Y,n,t,h⟩
  have he : Slice.Z i (coord d n t (x-d)) = x := by
    change d+edgePosition d n t (coord d n t (x-d)) = x
    rw [coord_eq h.profile,add_sub_cancel]
  have hh := hb j i (coord d n t (x-d))
  rw [he] at hh
  refine hh.trans ?_
  rw [jetConstant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (width_bounds h.profile hl t (x-d)).2 (hC _).le

theorem profile (h : Realized k M ε η Y n) (hk : 0 < k) (hM : 0 < M)
    (hc : c ∈ Icc M⁻¹ k⁻¹) (hL : 0 < L) (hl : Located d n c L)
    {C : ℕ → ℝ} (hC : ∀ j, 0 < C j)
    (hb : ∀ j (i : Slice k M) x,
      |iteratedDeriv (j+1) (i.n i.t) (Slice.Z i x)| +
        |iteratedDeriv j (fun y => deriv (fun s => i.n s y) i.t) (Slice.Z i x)| ≤
          C j*stretchWeight x) :
    c ∈ Icc (lowerConstant M L) (upperConstant k M L) ∧
      TailProfile ε c (lowerConstant M L) (upperConstant k M L) (jetConstant C L) Y := by
  have hn := h.profile
  have hcp := (inv_pos.mpr hM).trans_le hc.1
  refine ⟨⟨(min_le_left _ _).trans hc.1,hc.2.trans (le_max_left _ _)⟩,
    n,hn.classical,hn.smooth,fun t =>
    ⟨quantile d n t,hn.inverse_at t,fun x hx => ?_,fun x hx => ?_,fun x => ?_,
      jet_upper h hl hC hb t⟩⟩
  · change |edgePosition d n t x-x/c| ≤ _
    rw [← mul_div_cancel_left₀ (edgePosition d n t x) hcp.ne',← sub_div,
      abs_div,abs_of_pos hcp]
    exact (div_le_div₀ hL.le (hl t x hx) (inv_pos.mpr hM) hc.1).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hn.symm]
    have hh := (level_bounds hn hl t hx).1
    have he : 1-n t (d+x) ∈ Icc (lowerConstant M L*exp (-2*c*x))
        (upperConstant k M L*exp (-2*c*x)) :=
      ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (exp_pos _).le).trans hh.1,
        hh.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (exp_pos _).le)⟩
    exact ⟨he,he⟩
  exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
    (exp_pos _).le).trans (slope_lower h hk hM hl t x)

end Edge

theorem tails_goal : TailsGoal := by
  intro d hs W
  obtain ⟨k,M,hk,hM,hr⟩ := Edge.realized_small d hs W
  obtain ⟨L,hL,hl⟩ := Edge.uniform_location hk hM W d
  choose C hC hb using Edge.Slice.jet_bounds hk hM
  refine ⟨Edge.lowerConstant M L,Edge.upperConstant k M L,Edge.jetConstant C L,
    Edge.lower_positive hM L,Edge.upper_positive hk M L,Edge.jet_positive hC L,
    (hr.and hl).imp (fun _ _ _ _ h Y T ht => ?_)⟩
  obtain ⟨n,hn⟩ := h.1 Y ht.2.1
  exact Edge.profile hn hk hM (hn.rate_range hk ht.bound.1 ht.2.2.1.2.1)
    hL (h.2 Y T n ht hn) hC hb

end PeriodicFronts

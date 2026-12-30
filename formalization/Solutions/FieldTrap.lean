module
public import Solutions.FieldCone
public import Solutions.Steady
public import Solutions.Baire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Late-time small fields define closed sets on both physical spaces
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {U : Evolution d} {N : ℕ} {e : X d} {q₀ : D d}

theorem small_equilibrium (hs : floorS d < sLow) (hε : 0 < ε) (hη : 0 < η)
    (hl : ε < (sLow-floorS d)/10) (he : e ∈ equilibria d ε η) :
    |field (base e)| < 1/10 := by
  obtain ⟨A,⟨⟨hA,hR⟩,hL⟩,_⟩ := (steady_correspondence d ε η hε hη).1 e he
  have h₁ := Scalar.fold_min (x := A/7) (by positivity)
  rw [← neg_div,hR] at h₁
  have h₂ : log (1 + exp (-A*|d|/ε)) ≤ 1 := by
    have hh := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (abs_nonneg d)) hε.le)
    linarith only [hh,log_le_sub_one_of_pos (by positivity : 0 < 1 + exp (-A*|d|/ε))]
  have h₃ : sLow-floorS d ≤ 4*ε/A := by
    have hh := mul_le_of_le_one_right (by positivity : 0 ≤ 4*ε/A) h₂
    linarith only [h₁,hh]
  have hm := (le_div_iff₀ hA).mp h₃
  rw [hL.1,abs_of_neg (by linarith only [hA] : -A/7 < 0)]
  by_contra! hh
  have hb : 7/10 ≤ A := by linarith only [hh]
  linarith only [hl,hm,mul_le_mul_of_nonneg_left hb (sub_pos.mpr hs).le,hs]

/-- Starting the test at N+1 keeps all time evaluations strictly positive. -/
def trap (U : Evolution d) (N : ℕ) : Set (D d) :=
  {q | ∀ t ∈ Ici ((N:ℝ)+1), |electric (U q) t| ≤ 1/10}

theorem closed_trap (h : Flow ε η U) (N : ℕ) : IsClosed (trap U N) := by
  have he : trap U N = ⋂ t : ℝ, ⋂ _ : (N:ℝ)+1 ≤ t,
      {q | |electric (U q) t| ≤ 1/10} := by
    ext q
    simp [trap]
  rw [he]
  refine isClosed_iInter fun t => isClosed_iInter fun ht => ?_
  have ht' := lt_of_lt_of_le (by positivity : (0:ℝ)<(N:ℝ)+1) ht
  exact isClosed_le (((continuous_field d).comp
    ((continuous_base d).comp (h.2.2.1 t ht'))).abs) continuous_const

theorem captured (hs : floorS d < sLow) (hε : 0 < ε) (hη : 0 < η)
    (hl : ε < (sLow-floorS d)/10) (he : e ∈ equilibria d ε η)
    (ht : Tendsto (U q₀) atTop (𝓝 e)) : ∃ N : ℕ, q₀ ∈ trap U N := by
  have hh := ((((continuous_field d).comp (continuous_base d)).abs.tendsto e).comp ht).eventually_lt_const
    (small_equilibrium hs hε hη hl he)
  obtain ⟨t,h⟩ := eventually_atTop.mp hh
  obtain ⟨N,hN⟩ := exists_nat_gt t
  exact ⟨N,fun s hs => (h s (le_trans (by linarith only [hN]) hs)).le⟩

theorem trap_graph (h : WellPosed ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hsmall : η ≤ 1/1120) {p q : D d} (hp : p ∈ trap U N) (hq : q ∈ trap U N) :
    let t := (N:ℝ)+1
    |electric (U p) t - electric (U q) t| ≤ 8*gap (base (U p t)) (base (U q t)) := by
  have hn : 0 < (N:ℝ)+1 := by positivity
  have he (r : D d) (s : ℝ) (hs : (N:ℝ)+1 ≤ s) :
      base (U r s) = evolveD hε hη r s := by
    have ht := hn.trans_le hs
    rw [wellPosed_unique h hε hη r ht,evolveX_base hε hη r ht]
  have hu (r : D d) (hr : r ∈ trap U N) : low (evolveD hε hη r) ((N:ℝ)+1) := by
    intro t ht
    rw [← he r t ht]
    exact hr t ht
  dsimp only [electric]
  rw [he p _ le_rfl,he q _ le_rfl]
  exact physical hε hη hsmall hn p q (hu p hp) (hu q hq)

end FieldCone
end PeriodicFronts

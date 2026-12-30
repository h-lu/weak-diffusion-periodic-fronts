module
public import Solutions.PastSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A small terminal graph error from a fixed earlier positive lag
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

namespace Family
variable {P : Family d}

def Restart (P : Family d) (U : Evolution d) (T : ℝ) :=
  ∀ τ ∈ Ioc (0:ℝ) T, ∀ᶠ i in horizon, ∀ r ∈ Icc (0:ℝ) τ,
    U (base (P.Y i (-τ))) r = P.Y i (-τ+r)

theorem Valid.last_jet (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hb : FluxBound Φ K) (hK : 0 < K) (hν : 0 < ν) (hT : 0 < T)
    (ht : ∀ τ ∈ Ioc (0:ℝ) T, P.TightAt Φ ν (-τ) ∧ (P.linear Φ n).h (-τ) = 0)
    (hr : P.Restart (evolveX hε hη) T) :
    ∀ᶠ i in horizon, dist (jet (P.Y i 0)) (jet (Φ (P.phase i))) ≤ P.a i/2 := by
  obtain ⟨C,hC,hu⟩ := h.near 0
  obtain ⟨τ,hτ,hs⟩ := short_cost hε (show 0 < 2*K*C by positivity) (lt_min hT one_pos)
  have hτ' : τ ∈ Ioc (0:ℝ) T := ⟨hτ.1,(le_min_iff.mp hτ.2).1⟩
  have hτ₁ := (le_min_iff.mp hτ.2).2
  have hs' := hs τ ⟨hτ.1,le_rfl⟩
  have hv := h.small.const_mul C
  rw [mul_zero] at hv
  obtain ⟨ht',hh⟩ := ht τ hτ'
  filter_upwards [hr _ hτ',h.small_heat hε hη hc hn hh hν ht' hτ.1,hu,
    hv.eventually_le_const one_pos] with i hi he hd hy
  have ha : ∀ r ∈ Ioo (0:ℝ) τ,
      dist (evolveX hε hη (base (P.Y i (-τ))) r) (Φ (P.phase i + -τ+r)) ≤ C*P.a i := by
    intro r h₀
    rw [hi _ (Ioo_subset_Icc_self h₀),add_assoc]
    exact (hd _ ⟨by linarith only [h₀.1,hτ₁],by linarith only [h₀.2]⟩).2
  have hj := jet_update hε hη hc hb hK hτ.1 hy ha he
  rw [hi τ ⟨hτ.1.le,le_rfl⟩,add_assoc,neg_add_cancel,add_zero] at hj
  refine hj.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs' (h.pos i).le]

theorem Valid.small_last (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (c : ProfileControl ε ν H K Φ n) (hν : 0 < ν) (hT : 0 < T)
    (he : (P.linear Φ n).e 0 = 0) (hh : ∀ t, t ≤ 0 → (P.linear Φ n).h t = 0)
    (ht : ∀ t ∈ Icc (-T) 0, P.TightAt Φ ν t) (hr : P.Restart (evolveX hε hη) T) :
    ∀ᶠ i in horizon, dist (P.Y i 0) (Φ (P.phase i)) < P.a i := by
  obtain ⟨L,hL,hl⟩ := flux_bound c hν
  have hj := h.last_jet hε hη hc c.rep hl hL hν hT
    (fun τ hτ => ⟨ht _ ⟨neg_le_neg hτ.2,neg_nonpos.mpr hτ.1.le⟩,
      hh _ (neg_nonpos.mpr hτ.1.le)⟩) hr
  have hu := h.small_base hε hη hc c.rep (hh 0 le_rfl) he hν
    (ht _ ⟨neg_nonpos.mpr hT.le,le_rfl⟩) (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [hj,hu] with i hi hv
  rw [add_zero] at hv
  rw [dist_regular]
  linarith only [hv,hi,h.pos i]

end Family

end PastFlow

end Attract

end PeriodicFronts

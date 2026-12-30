module
public import Solutions.PastMild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The local heat formula on forward and complete solutions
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

variable {n₁ n₂ : ST}

theorem Step.congr (h : Step ε t n m₀) (ht : 0 < t)
    (hn : EqOn n n₁ (Icc 0 t)) (hm : EqOn m₀ n₂ (Icc 0 t)) : Step ε t n₁ n₂ := by
  have he (x : ℝ) : (fun r => sweep (kernelX ε (t-r)) (m₀ r) x)
      =ᵐ[volume.restrict (Ioo 0 t)] fun r => sweep (kernelX ε (t-r)) (n₂ r) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [hm (Ioo_subset_Icc_self hr)]
  refine ⟨fun u hu => ?_,fun x => (h.int x).congr (he x),fun x => ?_⟩
  · rw [← hn hu,← hm hu]
    exact h.nice u hu
  rw [← hn (right_mem_Icc.mpr ht.le),← hn (left_mem_Icc.mpr ht.le),
    ← integral_congr_ae (he x)]
  exact h.eqn x

theorem step_restart (h : Restarts ε n m₀) (hε : 0 < ε) (hn : OnStrips n)
    (hm : OnStrips m₀) (hs : 0 < s) (ht : 0 < t) :
    Step ε t (Family.refN n s) (Family.refN m₀ s) := by
  refine ⟨fun u hu => ?_,response_int hε hm hs ht.le,fun x => ?_⟩
  · have he := add_pos_of_pos_of_nonneg hs hu.1
    obtain ⟨C,_,hc⟩ := hn.uniform he
    obtain ⟨D,_,hd⟩ := hm.uniform he
    exact ⟨⟨hn.space he,C,hc⟩,hm.space he,D,hd⟩
  unfold Family.refN
  rw [add_zero]
  exact h s t hs ht x

def currentAt (Y : ℝ → X d) (n : ST) : ST := flux (F ∘ electric Y) n

theorem step_evolve (hε : 0 < ε) (hη : 0 < η) (p : PeriodicFronts.D d)
    (hs : 0 < s) (ht : 0 < t) :
    Step ε t (Family.refN (evolveN hε hη p) s)
      (Family.refN (currentAt (evolveX hε hη p) (evolveN hε hη p)) s) := by
  have hn := evolveN_strips hε hη p
  have hc := flux_strips ((amplitude_cont hε hη p).mono Ioi_subset_Ici_self) hn
  refine (step_restart (evolveN_restarts hε hη p) hε hn hc hs ht).congr ht
    (fun _ _ => rfl) (fun u hu => ?_)
  funext x
  simp only [Family.refN,currentAt,flux,amplitude,Function.comp_apply,electric,
    evolveX_base hε hη p (add_pos_of_pos_of_nonneg hs hu.1)]

theorem step_reference (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hn : ClassicalDensity ε univ Φ n) (s : ℝ) (ht : 0 < t) :
    Step ε t (Family.refN n s) (Family.refN (currentAt Φ n) s) := by
  have hh (u : ℝ) (hu : 0 ≤ u) : s-1 < s+u := by linarith
  have he (u : ℝ) (hu : 0 ≤ u) :
      n (s+u) = evolveN hε hη (base (Φ (s-1))) (1+u) := by
    rw [hn.earlier hc.1 hε hη (hh u hu),show s+u-(s-1)=1+u by ring]
  refine (step_evolve hε hη (base (Φ (s-1))) one_pos ht).congr ht
    (fun u hu => (he u hu.1).symm) (fun u hu => ?_)
  funext x
  unfold Family.refN currentAt flux
  simp only [he u hu.1,Function.comp_apply,electric,
    evolveX_complete hε hη hc.1 (s-1) (add_nonneg zero_le_one hu.1),
    show s-1+(1+u) = s+u by ring]

end PastFlow

end Attract

end PeriodicFronts

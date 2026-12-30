module
public import Solutions.ReturnChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lipschitz lifting of nearest phases for the actual periodic orbit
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

theorem Flight.inverse_time (f : Flight ν T κ K ρ U Φ) (hf : Flow ε η U)
    (hp : RegularPeriodic ε η Φ) (ht : LeastPeriod Φ T) (ha : deriv (electric Φ) a ≠ 0) :
    ∃ H, 0 < H ∧ ∀ t x : ℝ, |x| ≤ T/2 → |x| ≤ H*dist (Φ (t+x)) (Φ t) := by
  obtain ⟨m,hm,h⟩ := inverse_chord hf hp ht ha
  refine ⟨max (m*K) (T/2/ρ),(mul_pos hm f.constant).trans_le (le_max_left _ _),
    fun t x hx => ?_⟩
  rcases le_total (dist (Φ (t+x)) (Φ t)) ρ with hn|hn
  · obtain ⟨b,hb,hq⟩ := shift_in_period ht a t
    have he := hq 0
    rw [add_zero,add_zero] at he
    have hh := f.localDist _ _ hn b (Ico_subset_Icc_self hb)
    rw [hf.2.2.2.2 Φ hp.1 (t+x) b hb.1,he,hq] at hh
    refine (h x hx).trans ((mul_le_mul_of_nonneg_left hh hm.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  have hT := ht.1
  have hr := f.radius
  refine hx.trans ?_
  calc
    T/2 = (T/2/ρ)*ρ := (div_mul_cancel₀ _ hr.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) hn hr.le ((show 0 < T/2/ρ by positivity).le.trans
        (le_max_right _ _))

theorem rephase_of_time (hp : RegularPeriodic ε η Φ) (ht : LeastPeriod Φ T)
    (hh : 0 < H) (ha : ∀ t x : ℝ, |x| ≤ T/2 → |x| ≤ H*dist (Φ (t+x)) (Φ t)) :
    Rephase (H*2) Φ := by
  intro p t
  obtain ⟨s,hs⟩ := hp.min_dist p
  obtain ⟨b,hb,he⟩ := ht.2.1.exists_mem_Ico ht.1 s (t-T/2)
  refine ⟨b,by rwa [← he],?_⟩
  have h₀ := ha t (b-t) (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
  rw [add_sub_cancel] at h₀
  refine h₀.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.le
  refine (dist_triangle _ p _).trans ?_
  rw [dist_comm _ p,← he,hs,two_mul]
  exact add_le_add (distZero_le _ _ _) le_rfl

theorem Flight.rephase (f : Flight ν T κ K ρ U Φ) (hf : Flow ε η U)
    {W : Window} (hp : FirstReturn W ε η Φ T) :
    ∃ L, 0 < L ∧ Rephase L Φ := by
  obtain ⟨a,b,h⟩ := hp.2.2.2.2
  obtain ⟨H,hH,ha⟩ := f.inverse_time hf hp.1.1 hp.2.2.1 h.2.2.2.1.ne
  exact ⟨H*2,by positivity,rephase_of_time hp.1.1 hp.2.2.1 hH ha⟩

end Attract

end PeriodicFronts

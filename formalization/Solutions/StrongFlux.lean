module
public import Solutions.StrongProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local Lipschitz bound of the physical current in all three Sobolev components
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

def currentDiff (p q : PeriodicFronts.D d) := fun x => advect p.val x - advect q.val x

def FluxBound (Φ : ℝ → X d) (B : ℝ) :=
  ∀ (p : X d) t, dist p (Φ t) ≤ 1 → ∀ f, ContDiff ℝ 2 f →
    f =ᵐ[volume] density (base p) →
    Orders (currentDiff (base p) (base (Φ t))) (B*dist p (Φ t))

theorem field_lip (p q : X d) :
    |F (field (base p)) - F (field (base q))| ≤ 7*dist p q := by
  rw [F,F,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
  exact mul_le_mul_of_nonneg_left (field_part p q) (by norm_num)

theorem flux_bound (c : ProfileControl ε ν M K Φ n) (hν : 0 < ν) :
    ∃ B > (0:ℝ), FluxBound Φ B := by
  obtain ⟨H,hh,he⟩ := profile_factor c hν
  have hm := c.cap
  refine ⟨(M+7)*(13*(3+2*H))+7*H,by positivity,?_⟩
  intro p t hd f hf hfp
  have ht := c.rep.2.2.2.2 t (mem_univ _)
  have h₀ := JetBounds.of_states hf ht.2.1 hfp ht.1
  let E := F (field (base p))
  let A := F (field (base (Φ t)))
  have h₁ := (secant_product h₀ (he t).1 hd).scale E
  have h₂ := (he t).2.scale (E-A)
  have ha : |E-A| ≤ 7*dist p (Φ t) := field_lip _ _
  have hb : |E| ≤ M+7 := by
    have hi : |A| ≤ M := c.field _
    linarith only [abs_sub_abs_le_abs_sub E A,hi,ha,hd]
  refine ((h₁.add h₂).congr (g := currentDiff (base p) (base (Φ t))) ?_).weaken ?_
  · filter_upwards [advect_physical (base p),advect_physical (base (Φ t)),hfp,ht.1] with x hx hy hf' hn
    rw [currentDiff,hx,hy,hf',hn]
    dsimp only [E,A]
    ring
  · refine (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
      (mul_le_mul_of_nonneg_right ha hh.le)).trans_eq ?_
    ring

end Strong

end Attract

end PeriodicFronts

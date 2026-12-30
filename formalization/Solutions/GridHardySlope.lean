module
public import Solutions.GridHardyRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform estimate for projections above the center
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}

def rateBound (b r e T k a s m p : ℝ) :=
  T*s^2+b*r*m^2*p^2 ≤ b*k*b*e*a*s/2*p^2

theorem family_bound (he : 0 < e) (he' : e < p) (hs : 0 < s) (hT : 0 < T)
    (hz : 0 ≤ f.z sLow) (h₁ : c ≤ p) (h₂ : p-c ≤ s*(p-e))
    (hh : a*(p-c) ≤ t) (hl : l ≤ p/e)
    (hf : FamilyFit l τ m v k) (hW : PowerHardy.OneCover d f w e p τ T)
    (hR : PowerHardy.Restricted d f w e p t)
    (hb : rateBound (1+f.z sLow) (1-f.z sLow) e T k a s m (val n)) :
    |p-c| ≤ val n*(TrialFlow.trial d f w).No := by
  have hy := sub_pos.mpr he'
  obtain ⟨θ,hθ,hx⟩ := normalize_jump hs hy (sub_nonneg.mpr h₁) h₂
  have hr := PowerHardy.weaken he he' hz hR hh
  have ht := hr _ _ _ _ _ _ (hf.apply hl hθ) hT.le hW
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),← hx]
  rw [← hx,← mul_assoc a,← mul_assoc a] at ht
  exact hardy_ratio (add_pos_of_pos_of_nonneg one_pos hz) hy hT (nn _)
    (CutCost.No_nonneg _ _ _) ht hb

theorem above_restricted (hp : Recur.Peak d w G)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w) :
    let p := TrialFlow.project d (G 0) w
    PowerHardy.Restricted d (G 0) w (1/Ceiling.scaled d) p (UpperPrice.loss d (G 0) w p p) :=
  PowerHardy.peak_loss hp ⟨le_rfl,CutCost.project_above (hp.occurs.1 0) hp.speed ho
    (right_mem_Icc.mpr ((hp.occurs.1 0).level low_band).1)⟩

end Grid

end PeriodicFronts

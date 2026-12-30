module
public import Solutions.StrongFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Heat smoothing on finite differences and on the current difference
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

variable {a₀ b₀ : PeriodicFronts.D d}

theorem sweep_sub_ae {W : ℝ → ℝ} (hw : Integrable W)
    (hf : Measurable f) (hg : Measurable g)
    (ha : ∀ᵐ x, |f x| ≤ C) (hb : ∀ᵐ x, |g x| ≤ K) :
    sweep W (fun x => f x-g x) = fun x => sweep W f x - sweep W g x := by
  ext x
  have hi : Integrable (fun y => W (x-y)*f y) :=
    (hw.comp_sub_left x).mul_bdd (c := C) hf.aestronglyMeasurable
      (ha.mono fun _ h => by rw [Real.norm_eq_abs]; exact h)
  have hj : Integrable (fun y => W (x-y)*g y) :=
    (hw.comp_sub_left x).mul_bdd (c := K) hg.aestronglyMeasurable
      (hb.mono fun _ h => by rw [Real.norm_eq_abs]; exact h)
  simp only [sweep,mul_sub,integral_sub hi hj]

theorem sweep_orders (hε : 0 < ε) (ht : 0 < t) (p q : X d) :
    Orders (sweep (kernel ε t) (deltaN p q)) (dist (jet p) (jet q)) := by
  have hm : Measurable (deltaN p q) := (density_measurable _).sub (density_measurable _)
  have hb : ∀ᵐ x, |deltaN p q x| ≤ 1+1 := by
    filter_upwards [data_abs (base p),data_abs (base q)] with x hx hy
    exact (abs_sub _ _).trans (add_le_add hx hy)
  intro a ha j hj
  rw [diffN_sweep (heat_int hε ht) hm hb]
  exact (delta_orders p q a ha j hj).heat (diffN_meas hm a j) hε ht

theorem signal_orders (hε : 0 < ε) (ht : 0 < t) (h : Orders (currentDiff a₀ b₀) C) :
    Orders (fun x => signal ε t a₀.val x - signal ε t b₀.val x) (heatCost ε / √t * C) := by
  have ha := (Lp.stronglyMeasurable (advect a₀.val)).measurable
  have hb := (Lp.stronglyMeasurable (advect b₀.val)).measurable
  have hm : Measurable (currentDiff a₀ b₀) := ha.sub hb
  have hs : ∀ᵐ x, |currentDiff a₀ b₀ x| ≤ |F a₀.val.snd| / 4 + |F b₀.val.snd| / 4 := by
    filter_upwards [advect_bound a₀.val,advect_bound b₀.val] with x hx hy
    exact (abs_sub _ _).trans (add_le_add hx hy)
  have he : sweep (kernelX ε t) (currentDiff a₀ b₀) =
      fun x => signal ε t a₀.val x - signal ε t b₀.val x :=
    sweep_sub_ae (heatX_int hε ht) ha hb (advect_bound _) (advect_bound _)
  rw [← he]
  intro a ha' j hj
  rw [diffN_sweep (heatX_int hε ht) hm hs,mul_assoc]
  exact (h a ha' j hj).heatX (diffN_meas hm _ _) hε ht

end Strong

end Attract

end PeriodicFronts

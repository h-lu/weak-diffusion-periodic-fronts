module
public import Solutions.FieldTransverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The transverse direction required of any dense-range proof
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {U : Evolution d}

def pure : Ambient := WithLp.toLp 1 (0,1)

theorem pure_crossing : crossing pure := by
  change 8*‖(0:L1)‖ < |(1:ℝ)|
  norm_num

def lift : Variation := WithLp.toLp 1 (pure,0)

theorem lift_tangent (d : ℝ) : Tangent d 0 lift := by
  have h₁ : value lift =ᵐ[volume] (0 : ℝ → ℝ) :=
    Lp.coeFn_zero (E := ℝ) (p := 1) (μ := volume)
  have h₂ : ((0:L2) : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := Lp.coeFn_zero ℝ 2 volume
  have hz (f : ℝ → ℝ) : (∫ z, f z * (0:L2) z) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    filter_upwards [h₂] with z hz
    rw [hz,Pi.zero_apply,mul_zero]
  have hw : WeakDx 0 0 := fun f _ _ => by rw [hz,hz,neg_zero]
  refine ⟨h₂.trans h₁.symm,hw,hw,(integral_congr_ae h₁).trans (by simp),?_⟩
  simp only [exponential,zero_mul,exp_zero,one_mul]
  exact (l1_integrable lift.fst.fst).abs

/-- Dense range in the full signed space more than suffices for transversality
in the unweighted physical density and scalar field. -/
theorem transverse_of_denseRange (hd : DenseRangeGoal) (hε : 0 < ε)
    (hη : 0 < η) (h : Flow ε η U) : transverse U := by
  intro t ht G hg hn
  obtain ⟨x,hx,hx'⟩ := (interior_denseX d).exists_mem_open hg hn
  let P : Variation →L[ℝ] Ambient := WithLp.fstL 1 ℝ Ambient Jet
  have hp : ∀ᶠ v in 𝓝 lift, crossing (P v) :=
    (P.continuous.tendsto lift).eventually
      (open_crossing.mem_nhds (show P lift ∈ {w | crossing w} from pure_crossing))
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨a,ha,w,_,hw,hv⟩ := hd d ε η hε hη U h x hx t ht _ (lift_tangent d) δ hδ
  have hi : ∀ᶠ r in 𝓝 (0:ℝ), a r ∈ G :=
    ha.2.1.eventually (hg.mem_nhds (ha.1.symm ▸ hx'))
  have hj : HasDerivAt (fun r => atTime U t (a r)) (P w) 0 :=
    P.hasFDerivAt.comp_hasDerivAt 0 hv
  exact pair_of_curve hi hj (he hw)

end FieldCone
end PeriodicFronts

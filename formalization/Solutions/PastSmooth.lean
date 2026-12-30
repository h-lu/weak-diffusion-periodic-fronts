module
public import Solutions.PastJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smoothness of a limiting history back to arbitrarily early times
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

structure SmoothHistory (ε η ν T s : ℝ) (Φ : ℝ → X d) (n : ST) (A : Vector) : Prop
    extends History ε η ν T s Φ n A where
  field : ContDiff ℝ ∞ A.e
  mass : ContDiff ℝ ∞ (Function.uncurry A.G)

variable {A : Vector}

theorem History.smooth (h : History ε η ν T s Φ n A) (hε : 0 < ε)
    (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hm : A.Mild ε (electric (translates Φ s)) (Family.refN n s)) :
    SmoothHistory ε η ν T s Φ n A := by
  have ho (l : ℝ) :=
    (h.linear.shift l).joint_order hε ((hc.1.electric_smooth hε hη).comp
      (contDiff_const.add (contDiff_const.add contDiff_id)))
      (h.profile.smooth.comp
        ((contDiff_const.add (contDiff_const.add contDiff_fst)).prodMk contDiff_snd))
      (h.regular hε hη hc hm l)
  refine ⟨h,contDiff_iff_contDiffAt.mpr fun t => ?_,contDiff_iff_contDiffAt.mpr fun z => ?_⟩
  · obtain ⟨l,hl⟩ := exists_lt t
    have hs : ContDiffOn ℝ ∞ (A.shift l).e (Ioi 0) :=
      contDiffOn_infty.mpr fun i => (ho l i).1
    have hg : ContDiffAt ℝ ∞ (fun r : ℝ => r-l) t := contDiffAt_id.sub contDiffAt_const
    refine ((hs.contDiffAt (Ioi_mem_nhds (sub_pos.mpr hl))).comp t hg).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    change A.e r = A.e (l+(r-l))
    congr 1 <;> ring
  obtain ⟨l,hl⟩ := exists_lt z.1
  have hs : ContDiffOn ℝ ∞ (Function.uncurry (A.shift l).G) forwardStrip :=
    contDiffOn_infty.mpr fun i => (ho l i).2.1
  let g (w : ℝ × ℝ) := (w.1-l,w.2)
  have hg : ContDiffAt ℝ ∞ g z :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd
  have hv : forwardStrip ∈ 𝓝 (g z) :=
    prod_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hl)) univ_mem
  refine ((hs.contDiffAt hv).comp z hg).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  change A.G p.1 p.2 = A.G (l+(p.1-l)) p.2
  congr 1 <;> ring

theorem smooth_of_obstruction (hε : 0 < ε) (hη : 0 < η)
    (hp : FirstReturn W ε η Φ T) (hv : Equipped ε η Φ T)
    (ho : Obstruction (edgeRate ε Φ T) T (evolveX hε hη) Φ) :
    ∃ s n A, SmoothHistory ε η (edgeRate ε Φ T) T s Φ n A := by
  obtain ⟨hν,H,K,n,c⟩ := hv
  have hc := hp.1.1
  have ht := hp.2.2.1.1
  have hr := hp.2.2.1.2.1
  obtain ⟨V,δ,hf⟩ := profile_flight hε hη hc ht hr c hν rfl
  obtain ⟨B,M,h⟩ := Batch.extract ho ht hr
  have hn := profile_full hε hη hc c.rep
  have hh : History ε η (edgeRate ε Φ T) T B.center Φ n ((B.family T hε hη).linear Φ n) :=
    ⟨hν,hn,h.system hf hc c,h.aligned hf hc c,h.nonzero hf hc c⟩
  exact ⟨B.center,n,_,hh.smooth hε hη hc (B.mild hε hη hc hn ht (h.valid hf hc c))⟩

end PastFlow

end Attract

end PeriodicFronts

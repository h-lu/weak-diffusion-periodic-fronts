module
public import Solutions.GaugeRetention
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial compactness for the weighted variations at arbitrary past times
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


open SpaceJet

theorem spatial_diagonal {G : ℕ → ℝ → ℝ}
    (hs : SpaceJet.Smooth G) (hb : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ i x, |iteratedDeriv n (G i) x| ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ U : ST,
      SmoothLimit univ (fun i _ => G (σ i)) U := by
  choose C hc h using hb
  have hl (n i : ℕ) (x y : ℝ) :
      dist (dx n G i x) (dx n G i y) ≤ C (n+1)*dist x y := by
    rw [Real.dist_eq,Real.dist_eq]
    refine slope_bound (fun u => ((hs.diff n i).differentiable (by simp) u).hasDerivAt) ?_ y x
    intro u
    simpa only [dx,iteratedDeriv_succ] using h (n+1) i u
  obtain ⟨σ,hσ,g,hg⟩ := uniform_diagonal (fun n => dx n G) C (fun n => C (n+1))
    (fun _ => hc _) h hl
  refine ⟨σ,hσ,_,SmoothLimit.of_all (g := fun n _ => g n) (fun i _ => hs (σ i)) ?_⟩
  intro n
  exact (hg n).compose (f := @Prod.snd ℝ ℝ) (fun _ _ => continuousAt_snd) (mapsTo_univ _ _)

theorem undo (f : ℝ → ℝ) (hx : x ∈ openLevels) :
    Zoom.warp weight f (artanh x)*Barrier.cap weight x = f x := by
  rw [Zoom.warp,tanh_artanh hx,Mix.power,Barrier.cap,Real.rpow_neg (B_pos hx).le,
    mul_comm _ (f x),mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos (B_pos hx) weight).ne',mul_one]

theorem compact_spatial {G : ℕ → ℝ → ℝ}
    (hs : ∀ i, Mix.Smooth (G i)) (hb : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ i x, |iteratedDeriv n (Zoom.warp weight (G i)) x| ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : ℝ → ℝ, Mix.Smooth f ∧
      ∀ n : ℕ, ContinuousLimit openLevels (fun i => iteratedDeriv n (G (σ i))) (iteratedDeriv n f) := by
  have hh : SpaceJet.Smooth (fun i => Zoom.warp weight (G i)) :=
    fun i => ((Mix.power_smooth weight).mul (hs i)).comp_contDiff stretch_smooth stretch_mem
  obtain ⟨σ,hσ,U,hU⟩ := spatial_diagonal hh hb
  have hu := hU.change isOpen_univ isOpen_Ioo artanh_smooth (Barrier.smooth weight) (mapsTo_univ _ _)
  let F := fun t x => U t (artanh x)*Barrier.cap weight x
  have hv : SmoothLimit openLevels (fun i _ => G (σ i)) F :=
    hu.congr isOpen_Ioo (fun _ _ _ hx => (undo _ hx).symm) (fun _ _ _ => rfl)
  refine ⟨σ,hσ,F 0,hv.smooth 0,fun n => ?_⟩
  exact (hv.jets n).compose (f := fun x : ℝ => ((0:ℝ),x))
    (fun _ _ => continuousAt_const.prodMk_nhds continuousAt_id)
    (fun _ hx => ⟨mem_univ _,hx⟩)


end Gauge

end PastFlow

end Attract

end PeriodicFronts

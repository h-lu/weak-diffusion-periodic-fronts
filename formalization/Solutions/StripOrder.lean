module
public import Solutions.StripClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Parabolic control at each derivative order on a shorter strip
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

open SpaceJet
namespace Interior
variable {ι : Type*} {A B₁ C₁ H₁ F₁ G₁ w₁ : ι → ℝ → ℝ} {D₁ : ℕ → ℝ}


def Slab.velocity (p : Slab a D₁) (t : ℝ) :=
  output (p.A t) (p.B₁ t) (p.C₁ t) (p.H₁ t) (p.u t)

theorem velocity_growth (hf : Through N (values a D₁ V)) (hv : 0 ≤ V) :
    Growth (scale N (values a D₁ V))
      (dx N (select Slab.velocity)-select Slab.A*dx (N+2) (values a D₁ V)) := by
  have hh (i : Index a D₁ V) := i.slab.controls i.t (i.strip hv)
  have ha := through (F₁ := select (V := V) Slab.A) (fun i => (hh i).1) N
  have hb := through (F₁ := select (V := V) Slab.B₁) (fun i => (hh i).2.1) N
  have hc := through (F₁ := select (V := V) Slab.C₁) (fun i => (hh i).2.2.1) N
  have hd := through (F₁ := select (V := V) Slab.H₁) (fun i => (hh i).2.2.2) N
  have he := error ha hb hc hd hf
  have hu : rate (select Slab.A) (select Slab.B₁) (select Slab.C₁) (select Slab.H₁)
      (values a D₁ V) = select Slab.velocity :=
    funext (fun i => rate_eq _ _ _ _ _ i)
  rwa [hu] at he

theorem at_order (ha : 0 < a) (hv : 0 ≤ V) (hf : Through N (values a D₁ V)) :
    ∃ C > (0:ℝ), ∀ p : Slab a D₁, Strip a C (p.l+V) p.r (dx N p.u) (dx N p.velocity) := by
  obtain ⟨C,hC,hb⟩ := hf.bound N le_rfl
  obtain ⟨L,hL,he⟩ := velocity_growth hf hv
  refine ⟨max C L,lt_max_of_lt_left hC,fun p =>
    ⟨ha,lt_max_of_lt_left hC,?_,p.joint N,p.smooth.diff N,?_,?_⟩⟩
  · intro t ht x
    exact (hb ⟨p,t,ht⟩ x).trans (by simp)
  · intro t ht x
    exact p.time t ⟨(le_add_of_nonneg_right hv).trans_lt ht.1,ht.2⟩ N x
  intro t ht x
  let i : Index a D₁ V := ⟨p,t,Ioc_subset_Icc_self ht⟩
  refine ⟨p.A t x,p.elliptic _ (i.strip hv) _,?_⟩
  have hh := he i x
  simp only [Pi.sub_apply,Pi.mul_apply,scale,dx_succ (N+1),dx_succ N,dx_one] at hh
  have hu : 1 ≤ 1+|deriv (dx N p.u t) x| := le_add_of_nonneg_right (abs_nonneg _)
  exact hh.trans (mul_le_mul (le_max_right C L) (le_self_pow₀ hu (by decide : 2 ≠ 0))
    (zero_le_one.trans hu) (hC.le.trans (le_max_left _ _)))


end Interior

end PastFlow

end Attract

end PeriodicFronts

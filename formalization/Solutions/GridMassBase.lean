module
public import Solutions.GridLogBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The grid denominator at the exterior logarithm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

def massDen : ℕ := 2*base
def massLog (i : ℕ) : Band := 2 * logRatio massDen (massDen-i)

theorem mass_two : val massDen = 2 := by norm_num [massDen,val,base]

theorem mass_log (hi : i ≤ base) : Hit (massLog i) (MassDistance.base (val i)) :=
  mass_log_general (n := massDen) (i := i) (hi.trans_lt (show base < massDen by decide +kernel)) (closed hi).2 mass_two

def enclose (F : ℕ → Band) (P : Band) : Band := ⟨(F P.lo).lo,(F P.hi).hi⟩

theorem Hit.image (hp : Hit P x) (hi : P.hi ≤ base) (F : ℕ → Band) (g : ℝ → ℝ)
    (hF : ∀ {i : ℕ}, i ≤ base → Hit (F i) (g (val i)))
    (hg : ∀ ⦃x y : ℝ⦄, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → x ≤ y → g x ≤ g y) :
    Hit (enclose F P) (g x) := by
  have hl := hp.ok.trans hi
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨hp.nn,hp.2.trans (closed hi).2⟩
  exact ⟨(hF hl).1.trans (hg (closed hl) hx hp.1),
    (hg hx (closed hi) hp.2).trans (hF hi).2⟩

def massBand (P : Band) : Band := enclose massLog P

theorem Hit.mass (hp : Hit P x) (hi : P.hi ≤ base) :
    Hit (massBand P) (MassDistance.base x) :=
  hp.image hi massLog MassDistance.base mass_log (fun _ _ => mass_log_mono)

end Grid

end PeriodicFronts

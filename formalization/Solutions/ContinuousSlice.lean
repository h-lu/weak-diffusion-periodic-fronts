module
public import Solutions.ImpulseLimit
public import Solutions.ShiftedBounds
public import Solutions.SpatialEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Compatible physical data with an extra vanishing continuous representative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
open scoped ZeroAtInfty
abbrev TailSpace := C₀(ℝ, ℝ)
abbrev LiftSpace := Ambient × TailSpace
variable {p₀ q₀ : D d} {z w : LiftSpace}

def Fits (q : D d) (z : LiftSpace) : Prop :=
  z.1 = q.val ∧ (z.2 : ℝ → ℝ) =ᵐ[volume] (fun x => density q x - ref x)

def slice (d : ℝ) : Set LiftSpace := {v | ∃ q : D d, Fits q v}

theorem Fits.unique (hp : Fits p₀ z) (hq : Fits q₀ z) : p₀ = q₀ :=
  Subtype.ext (hp.1.symm.trans hq.1)

theorem Fits.eq (hp : Fits p₀ z) (hq : Fits p₀ w) : z = w := by
  apply Prod.ext (hp.1.trans hq.1.symm)
  ext x
  exact congrFun (Measure.eq_of_ae_eq (hp.2.trans hq.2.symm) (map_continuous z.2)
    (map_continuous w.2)) x

def pureLift : LiftSpace := (pure,0)

theorem Fits.kick (hp : Fits p₀ z) (r : ℝ) :
    Fits (FieldCone.kick p₀ r) (z+r • pureLift) := by
  constructor
  · change z.1 + r • pure = _
    rw [hp.1,kick_val]
  · filter_upwards [hp.2] with x hx
    change z.2 x + r * 0 = density p₀ x - ref x
    rw [mul_zero,add_zero,hx]

theorem convex_slice (d : ℝ) : Convex ℝ (slice d) := by
  rintro z ⟨p,hp⟩ w ⟨q,hq⟩ a b ha hb he
  let u := a • p.val.fst + b • q.val.fst
  have hu : (u : ℝ → ℝ) =ᵐ[volume] fun x => a*p.val.fst x + b*q.val.fst x := by
    filter_upwards [Lp.coeFn_add (a • p.val.fst) (b • q.val.fst),
      Lp.coeFn_smul a p.val.fst,Lp.coeFn_smul b q.val.fst] with x hx hx' hx''
    simp only [u,hx,Pi.add_apply,hx',hx'',Pi.smul_apply,smul_eq_mul]
  have hi : (fun x => step x + u x) =ᵐ[volume]
      fun x => a*density p x + b*density q x := by
    filter_upwards [hu] with x hx
    rw [hx,density,density]
    linear_combination -(step x)*he
  have hr : ∀ᵐ x : ℝ, step x + u x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [data_range p,data_range q,hi] with x hx hx' hx''
    rw [hx'']
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hx'.1),
      (add_le_add (mul_le_of_le_one_right ha hx.2)
        (mul_le_of_le_one_right hb hx'.2)).trans he.le⟩
  have hm : (∫ x, u x) = -d := by
    rw [integral_congr_ae hu,integral_add ((l1_integrable _).const_mul _)
      ((l1_integrable _).const_mul _),integral_const_mul,integral_const_mul,
      p.property.2,q.property.2,← add_mul,he,one_mul]
  let k : D d := ⟨a • p.val + b • q.val,hr,hm⟩
  refine ⟨k,?_,?_⟩
  · change a • z.1 + b • w.1 = a • p.val + b • q.val
    rw [hp.1,hq.1]
  filter_upwards [hp.2,hq.2,hi] with x hx hx' hx''
  change a*z.2 x + b*w.2 x = step x + u x - ref x
  rw [hx,hx',hx'']
  linear_combination -(ref x)*he

end FieldCone
end PeriodicFronts

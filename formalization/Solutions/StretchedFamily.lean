module
public import Solutions.StretchedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The divergence equation and its uniform coefficient bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

open SpaceJet
variable {k M : ℝ}

def stretchFlux (u : ℝ → ℝ) (r x : ℝ) :=
  let a := (u x+stretchWeight x*r)⁻¹ * (u x+stretchWeight x*r)⁻¹
  a*deriv u x + 2*tanh x*a*u x

def stretchRate (u : ℝ → ℝ) (r p x : ℝ) :=
  deriv (stretchFlux u r) x - 2*stretchWeight x*p

/-- An entire solution of the transformed scalar equation, with a prescribed
uniform bound for each undifferentiated coefficient. -/
structure Stretched (k M : ℝ) where
  u : ST
  r : ℝ → ℝ
  p : ℝ → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry u)
  shift : ∀ t, |r t| ≤ M
  pressure : ∀ t, |p t| ≤ 1/k
  range : ∀ t x, u t x + stretchWeight x*r t ∈ Icc k M
  time : ∀ t x, HasDerivAt (fun s => u s x) (stretchRate (u t) (r t) (p t) x) t

namespace Stretched

abbrev Index (k M : ℝ) := Stretched k M × ℝ
abbrev Family (k M : ℝ) := Index k M → ℝ → ℝ

def U : Family k M := fun i => i.1.u i.2
def radius : Family k M := fun i _ => i.1.r i.2
def centre : Family k M := fun i _ => i.1.p i.2
def V : Family k M := U + (fun _ => stretchWeight)*radius
def A : Family k M := V⁻¹*V⁻¹
def transport : Family k M := (fun _ _ => 2)*(fun _ => tanh)*A*U
def forcing : Family k M := (fun _ _ => 2)*(fun _ => stretchWeight)*centre
def velocity : Family k M := dx 1 (A*dx 1 U + transport) - forcing

theorem velocity_eq (i : Index k M) :
    velocity i = stretchRate (U i) (i.1.r i.2) (i.1.p i.2) := by
  unfold velocity
  rw [Pi.sub_apply,dx_one]
  have he : (A*dx 1 U + transport : Family k M) i = stretchFlux (U i) (i.1.r i.2) := by
    rw [Pi.add_apply,Pi.mul_apply,dx_one]
    rfl
  rw [he]
  rfl

theorem time_eq (i : Stretched k M) (t x : ℝ) :
    HasDerivAt (fun s => i.u s x) (velocity (i,t) x) t := by
  rw [velocity_eq]
  exact i.time t x

theorem spatial : Smooth (U : Family k M) := by
  intro i
  exact i.1.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem V_range (i : Index k M) (x : ℝ) : V i x ∈ Icc k M := i.1.range _ _

theorem elliptic (hk : 0 < k) (i : Index k M) (x : ℝ) : M⁻¹*M⁻¹ ≤ A i x := by
  have he := V_range i x
  have hu := inv_anti₀ (hk.trans_le he.1) he.2
  have hp := inv_pos.mpr ((hk.trans_le he.1).trans_le he.2)
  exact mul_self_le_mul_self hp.le hu

theorem radius_bound (hM : 0 < M) (n : ℕ) : Through n (radius : Family k M) :=
  Through.scalar hM (fun i => i.1.shift i.2) n

theorem force_bound (hk : 0 < k) (n : ℕ) : Through n (forcing : Family k M) :=
  ((Through.const 2 n).mul (weight_family n)).mul
    (Through.scalar (one_div_pos.mpr hk) (fun i => i.1.pressure i.2) _)

theorem U_initial (hk : 0 < k) (hM : 0 < M) : Through 0 (U : Family k M) := by
  have hv : Growth 1 (V : Family k M) := by
    refine Growth.of_le hM (fun i x => ?_)
    have hh := V_range i x
    rw [abs_of_pos (hk.trans_le hh.1)]
    exact hh.2
  have hh := hv.sub ((weight_family 0).mul (radius_bound (k := k) hM 0)).base
  unfold V at hh
  exact Through.start spatial (by simpa only [add_sub_cancel_right] using hh)

variable {n : ℕ}

def gradWeight (n : ℕ) : Family k M := fun i x => 1+|dx (n+1) U i x|

theorem grad_one (n : ℕ) : 1 ≤ (gradWeight n : Family k M) :=
  fun _ _ => le_add_of_nonneg_right (abs_nonneg _)

theorem U_top (h : Through n (U : Family k M)) : Top n (gradWeight n) (U : Family k M) := by
  refine ⟨h,1,one_pos,fun i x => ?_⟩
  rw [one_mul]
  exact le_add_of_nonneg_left one_pos.le

theorem A_top (hk : 0 < k) (hM : 0 < M) (h : Through n (U : Family k M)) :
    Top n (gradWeight n) (A : Family k M) := by
  have hg := grad_one (k := k) (M := M) n
  have hv : Top n (gradWeight n) (V : Family k M) := (U_top h).add
    (((weight_family (n+1)).mul (radius_bound hM (n+1))).top hg)
  have he := hv.inv hg hk (fun _ _ => (V_range _ _).1)
  exact he.mul he hg


theorem transport_top (hk : 0 < k) (hM : 0 < M) (h : Through n (U : Family k M)) :
    Top n (gradWeight n) (transport : Family k M) := by
  have hg := grad_one (k := k) (M := M) n
  exact ((((Through.const 2 _).mul (tanh_family _)).top hg).mul
    (A_top hk hM h) hg).mul (U_top h) hg

theorem parabolic_error (hk : 0 < k) (hM : 0 < M) (h : Through n (U : Family k M)) :
    Growth (gradWeight n*gradWeight n) (dx n (velocity : Family k M) - A*dx (n+2) U) := by
  have hg := grad_one (k := k) (M := M) n
  have hg' : (gradWeight n : Family k M) ≤ gradWeight n*gradWeight n :=
    fun i x => le_mul_of_one_le_right (zero_le_one.trans (hg i x)) (hg i x)
  have ha := A_top hk hM h
  have ht := transport_top hk hM h
  have hf := force_bound (M := M) hk n
  have hs := ha.smooth.mul (h.smooth.diff 1)
  have hh := ((flux_error ha (U_top h) hg).add
    (ht.last.mono hg')).sub ((hf.bound n le_rfl).mono (hg.trans hg'))
  unfold velocity
  rw [dx_sub ((hs.add ht.smooth).diff _) hf.smooth,← dx_succ' n,dx_add hs ht.smooth]
  convert hh using 1
  abel

end Stretched
end PeriodicFronts

module
public import Solutions.EdgeEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Physical derivatives preserve a factor of the stretched level weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
open SpaceJet
variable {k M : ℝ}

/-- Indices include all physical times and every physical trajectory
with the given uniform stretched estimates. -/
structure Slice (k M : ℝ) where
  d : ℝ
  ε : ℝ
  η : ℝ
  Y : ℝ → X d
  n : ST
  t : ℝ
  actual : Realized k M ε η Y n

namespace Slice
abbrev Family (k M : ℝ) := Slice k M → ℝ → ℝ
variable {f g : Family k M}

def P : Family k M := fun i => edgePressure i.d i.n i.t
def Z : Family k M := fun i x => i.d+edgePosition i.d i.n i.t x
def N : Family k M := fun i => i.n i.t
def Nt : Family k M := fun i x => deriv (fun t => i.n t x) i.t

def step (g : Family k M) : Family k M :=
  P * (dx 1 g - (fun _ _ => 2) * (fun _ => tanh) * g)

def initial : Family k M := P * (fun _ _ => 1/2)
def source : Family k M :=
  (fun i _ => -F (electric i.Y i.t)) * (fun _ => tanh) * initial +
    (fun i _ => i.ε) * step initial

theorem allP (hk : 0 < k) (hM : 0 < M) (j : ℕ) :
    Through j (P : Family k M) := by
  have hu := Stretched.pressure_bounds hk hM j
  refine ⟨fun i => ?_,fun a ha => ?_⟩
  · obtain ⟨v,_,hv⟩ := i.actual.indices i.t
    rw [P,hv]
    exact hu.smooth v
  obtain ⟨C,hC,hb⟩ := hu.bound a ha
  refine ⟨C,hC,fun i x => ?_⟩
  obtain ⟨v,_,hv⟩ := i.actual.indices i.t
  rw [dx,P,hv]
  exact hb v x

theorem step_bound (hk : 0 < k) (hM : 0 < M) (hg : ∀ j, Through j g) (j : ℕ) :
    Through j (step g) :=
  (allP hk hM j).mul ((hg (j+1)).derivative.sub
    (((Through.const 2 j).mul (tanh_family j)).mul (hg j)))

theorem initial_bound (hk : 0 < k) (hM : 0 < M) (j : ℕ) :
    Through j (initial : Family k M) :=
  (allP hk hM j).mul (Through.const _ _)

theorem source_bound (hk : 0 < k) (hM : 0 < M) (j : ℕ) :
    Through j (source : Family k M) := by
  have he : Through j (fun (i : Slice k M) (_ : ℝ) => i.ε) :=
    Through.scalar one_pos (fun i => (abs_of_pos i.actual.visc).le.trans i.actual.unit) j
  have hf : Through j (fun (i : Slice k M) (_ : ℝ) => -F (electric i.Y i.t)) :=
    Through.scalar (by norm_num : (0:ℝ)<14) (fun i => by
      rw [abs_neg]; exact i.actual.field i.t) j
  exact ((hf.mul (tanh_family _)).mul (initial_bound hk hM j)).add
    (he.mul (step_bound hk hM (initial_bound hk hM) j))

def Lift (f g : Family k M) : Prop := ∀ i x, f i (Z i x) = stretchWeight x * g i x

theorem N_smooth : Smooth (N : Family k M) := fun i => i.actual.profile.space i.t

theorem Nt_smooth : Smooth (Nt : Family k M) := by
  intro i
  have hh := i.actual.profile.smooth
  have he : Nt i = fun x => fderiv ℝ (Function.uncurry i.n) (i.t,x) (1,0) := by
    funext x
    exact (deriv_time_component (f := Function.uncurry i.n)
      (hh.differentiable (by simp) (i.t,x))).deriv
  rw [he]
  exact ((hh.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

theorem lifted_initial : Lift (dx 1 (N : Family k M)) initial := by
  intro i x
  rw [dx_one,N,Z,initial,Pi.mul_apply,Pi.mul_apply,P,i.actual.profile.edge_density]
  ring

theorem Lift.diff (h : Lift f g) (hf : Smooth f) (hg : Smooth g) :
    Lift (dx 1 f) (step g) := by
  intro i x
  have hn := i.actual.profile
  have hz : HasDerivAt (Z i) (edgeSlope i.d i.n i.t x) x :=
    (hn.edge_space i.t x).const_add i.d
  have hh := (((hf i).differentiable (by simp) (Z i x)).hasDerivAt.comp x hz).unique
    (((stretchWeight_deriv x).fun_mul
      ((hg i).differentiable (by simp) x).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall (h i)))
  have hv := hn.edge_slope_pos i.t x
  simp only [dx_one,step,P,Pi.mul_apply,Pi.sub_apply,edgePressure,stretchWeight]
  rw [stretchWeight] at hh
  field_simp
  linarith only [hh]

theorem lifted_source (hk : 0 < k) (hM : 0 < M) :
    Lift (Nt : Family k M) source := by
  intro i x
  have hn := i.actual.profile
  have he : 1-2*i.n i.t (Z i x) = -tanh x := by
    have hy := hn.level_quantile i.t (stretch_mem x)
    unfold levelFn at hy
    unfold Z edgePosition
    linarith only [hy]
  have hh := (lifted_initial (k := k) (M := M)).diff (N_smooth.diff 1)
    (initial_bound hk hM 0).smooth i x
  have hd := lifted_initial i x
  simp only [dx_one,N] at hd hh
  rw [Nt,(hn.time i.t (Z i x)).deriv,he,hd,hh]
  simp only [source,Pi.add_apply,Pi.mul_apply]
  ring

/-- Each new physical spatial derivative acts on the remaining coefficient
by P times (d/dξ − 2 tanh ξ). -/
theorem Lift.estimates (h : Lift f g) (hk : 0 < k) (hM : 0 < M)
    (hf : Smooth f) (hg : ∀ j, Through j g) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, |dx j f i (Z i x)| ≤ C*stretchWeight x := by
  induction j generalizing f g with
  | zero =>
    obtain ⟨C,hC,hb⟩ := (hg 0).base
    refine ⟨C,hC,fun i x => ?_⟩
    have hh : |g i x| ≤ C := by simpa using hb i x
    rw [dx_zero,h i x,abs_mul,abs_of_pos (show 0 < stretchWeight x from B_pos (stretch_mem x)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right hh (B_pos (stretch_mem _)).le
  | succ j ih =>
    rw [dx_succ' j f]
    exact ih (h.diff hf (hg 0).smooth) (hf.diff 1) (step_bound hk hM hg)

theorem jet_bounds (hk : 0 < k) (hM : 0 < M) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Slice k M) x,
      |iteratedDeriv (j+1) (i.n i.t) (Z i x)| +
        |iteratedDeriv j (fun y => deriv (fun s => i.n s y) i.t) (Z i x)| ≤
          C*stretchWeight x := by
  obtain ⟨A,hA,ha⟩ := (lifted_initial (k := k) (M := M)).estimates hk hM
    (N_smooth.diff 1) (initial_bound hk hM) j
  obtain ⟨B,hB,hb⟩ := (lifted_source hk hM).estimates hk hM Nt_smooth (source_bound hk hM) j
  refine ⟨A+B,add_pos hA hB,fun i x => ?_⟩
  rw [add_mul]
  rw [← dx_succ' j] at ha
  exact add_le_add (ha i x) (hb i x)

end Slice
end Edge
end PeriodicFronts

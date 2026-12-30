module
public import Solutions.JointRegularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-!
# Two-variable calculus for the inverse position

The field of inverse positions is obtained from the local inverse of
(t,x) ↦ (t,m(t,x)). Strict spatial monotonicity identifies these local
inverses with the same global choice.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {f : ℝ × ℝ → ℝ} {x t a b : ℝ} {p : ℝ × ℝ}

theorem deriv_time_component (h : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun s => f (s,x)) (fderiv ℝ f (t,x) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem deriv_space_component (h : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun y => f (t,y)) (fderiv ℝ f (t,x) (0,1)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

theorem plane_linear (L : (ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ) :
    L z = L (1,0) * z.1 + L (0,1) * z.2 := by
  conv_lhs => rw [show z = z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) by ext <;> simp]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm z.1,mul_comm z.2]

theorem plane_derivative (h : DifferentiableAt ℝ f (t,x))
    (ha : HasDerivAt (fun s => f (s,x)) a t) (hb : HasDerivAt (fun y => f (t,y)) b x) :
    HasFDerivAt f (twoPartials a b) (t,x) := by
  have hh : fderiv ℝ f (t,x) = twoPartials a b := by
    apply ContinuousLinearMap.ext
    intro z
    rw [plane_linear,twoPartials_apply,(deriv_time_component h).unique ha,
      (deriv_space_component h).unique hb]
  exact hh ▸ h.hasFDerivAt

theorem triangular_inverse_smooth {g : ℝ × ℝ → ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p)
    (hg : Function.LeftInverse g (fun z => (z.1,f z)))
    (hb : fderiv ℝ f p (0,1) ≠ 0) :
    ContDiffAt ℝ ∞ g (p.1,f p) := by
  let F := fun z => (z.1,f z)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p)
  have hi : Function.Injective L.toLinearMap := by
    intro u v huv
    change (u.1,fderiv ℝ f p u) = (v.1,fderiv ℝ f p v) at huv
    obtain ⟨he,he'⟩ := Prod.mk.inj huv
    rw [plane_linear _ u,plane_linear _ v,he] at he'
    exact Prod.ext he (mul_left_cancel₀ hb (add_left_cancel he'))
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hd : HasFDerivAt F (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) p :=
    hasFDerivAt_fst.prodMk (hf.differentiableAt (by simp)).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ F p := contDiffAt_fst.prodMk hf
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine (hc.to_localInverse hd hn).congr_of_eventuallyEq ?_
  exact (hc.hasStrictFDerivAt hd hn).localInverse_unique (Eventually.of_forall hg)


theorem mixed_partials (h : ContDiffAt ℝ ∞ f (t,x))
    (hd : ∀ᶠ p in 𝓝 (t,x), DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => deriv (fun y => f (s,y)) x)
      (deriv (fun y => deriv (fun s => f (s,y)) t) x) t := by
  let L := fderiv ℝ f
  let D := fderiv ℝ L (t,x)
  have hg : HasFDerivAt L D (t,x) :=
    ((h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have h₁ : HasDerivAt (fun r => L (r,x)) (D (1,0)) t :=
    hg.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have h₂ : HasDerivAt (fun y => L (t,y)) (D (0,1)) x :=
    hg.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  have hx := h₁.clm_apply (hasDerivAt_const t ((0,1) : ℝ × ℝ))
  have ht := h₂.clm_apply (hasDerivAt_const x ((1,0) : ℝ × ℝ))
  simp only [map_zero,add_zero] at hx ht
  have ht' : HasDerivAt (fun y => deriv (fun s => f (s,y)) t) (D (0,1) (1,0)) x := by
    refine ht.congr_of_eventuallyEq ?_
    have hi : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝 (t,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hi.eventually hd] with y hy
    exact (deriv_time_component hy).deriv
  rw [ht'.deriv]
  have he : D (1,0) (0,1) = D (0,1) (1,0) :=
    h.isSymmSndFDerivAt (by simp) _ _
  rw [← he]
  refine hx.congr_of_eventuallyEq ?_
  have hi : Tendsto (fun r => (r,x)) (𝓝 t) (𝓝 (t,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hi.eventually hd] with r hr
  exact (deriv_space_component hr).deriv

end PeriodicFronts

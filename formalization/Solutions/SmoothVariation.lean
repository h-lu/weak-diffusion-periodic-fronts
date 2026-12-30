module
public import Solutions.CutError
public import Checks.Variations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Realizing physical signed variations and measuring their strong distance
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d μ e : ℝ} {v : Variation} {f : ℝ → ℝ}

theorem dist_coords (x y : X d) : dist (coords x) (coords y) = dist x y := by
  rw [dist_regular,WithLp.prod_dist_eq_of_L1]
  rfl

theorem isometry_coords (d : ℝ) : Isometry (coords (d := d)) :=
  Isometry.of_dist_eq dist_coords

theorem Plan.Tangent.realize (h : Tangent d μ v) (x : X d)
    (hr : ∀ᵐ z, density (base x) z + value v z ∈ Icc (0:ℝ) 1) :
    ∃ y : X d, coords y = v + coords x ∧ deltaN y x =ᵐ[volume] value v := by
  let p := v.fst + (base x).val
  have he : (p.fst : ℝ → ℝ) =ᵐ[volume] fun z => value v z + (base x).val.fst z :=
    Lp.coeFn_add _ _
  have hp : (∀ᵐ z, step z + p.fst z ∈ Icc (0:ℝ) 1) ∧ (∫ z, p.fst z) = -d := by
    constructor
    · filter_upwards [hr,he] with z hz hz'
      rw [hz',add_comm (value v z),← add_assoc]
      exact hz
    have hv : Integrable (value v) := l1_integrable _
    rw [integral_congr_ae he,integral_add hv (l1_integrable _),h.2.2.2.1,
      zero_add]
    exact (base x).property.2
  let q : D d := ⟨p,hp⟩
  have hq : density q =ᵐ[volume] fun z => density (base x) z + value v z := by
    filter_upwards [he] with z hz
    change step z + p.fst z = (step z + (base x).val.fst z) + value v z
    rw [hz,add_comm (value v z),add_assoc]
  have hj : SobolevGraph q (v.snd + jet x) := by
    have hx : SobolevGraph (base x) (jet x) := x.property
    refine ⟨?_,?_,?_⟩
    · filter_upwards [Lp.coeFn_add v.snd.fst (jet x).fst,h.1,hx.1,hq] with z ha hb hc hd
      change (v.snd.fst + (jet x).fst) z = density q z - ref z
      rw [ha,Pi.add_apply,hb,hc,hd]
      ring
    · simpa only [one_smul] using! weak_affine hx.2.1 h.2.1 1
    · simpa only [one_smul] using! weak_affine hx.2.2 h.2.2.1 1
  refine ⟨⟨WithLp.toLp 1 (q,v.snd + jet x),hj⟩,rfl,?_⟩
  filter_upwards [hq] with z hz
  exact (congrArg (· - density (base x) z) hz).trans (add_sub_cancel_left _ _)

def CutRegular.vector (h : CutRegular f) (e : ℝ) : Variation :=
  WithLp.toLp 1 (WithLp.toLp 1 ((memLp_one_iff_integrable.mpr h.integrable).toLp f,e),
    WithLp.toLp 2 (h.zero.toLp f,WithLp.toLp 2
      (h.one.toLp (deriv f),h.two.toLp (deriv (deriv f)))))

theorem CutRegular.vector_ae (h : CutRegular f) (e : ℝ) :
    value (h.vector e) =ᵐ[volume] f := (memLp_one_iff_integrable.mpr h.integrable).coeFn_toLp

theorem CutRegular.tangent (h : CutRegular f) (d e : ℝ) (hm : (∫ z, f z) = 0) :
    Tangent d 0 (h.vector e) := by
  have hv := h.vector_ae e
  have hc := smooth_deriv h.smooth
  exact ⟨h.zero.coeFn_toLp.trans hv.symm,
    weak_of_deriv h.zero h.one (fun x => (h.smooth.differentiable (by simp) x).hasDerivAt)
      hc.continuous,
    weak_of_deriv h.one h.two (fun x => (hc.differentiable (by simp) x).hasDerivAt)
      (smooth_deriv hc).continuous,
    (integral_congr_ae hv).trans hm,by
      simp only [exponential,zero_mul,exp_zero,one_mul]
      exact (l1_integrable (h.vector e).fst.fst).abs⟩

theorem jet_norm_bound (J : Jet) :
    ‖J‖ ≤ ‖J.fst‖ + ‖J.snd.fst‖ + ‖J.snd.snd‖ := by
  have h := jet_dist_sq J 0
  change dist J 0 ^ 2 = dist J.fst 0 ^ 2 + dist J.snd.fst 0 ^ 2 + dist J.snd.snd 0 ^ 2 at h
  simp only [dist_zero_right] at h
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [norm_nonneg J.fst,norm_nonneg J.snd.fst,norm_nonneg J.snd.snd]

theorem CutRegular.norm_bound (h : CutRegular f) (e : ℝ) :
    ‖h.vector e‖ ≤ ((∫ z, |f z|) + |e|) +
      (size₂ f + size₂ (deriv f) + size₂ (deriv (deriv f))) := by
  rw [WithLp.prod_norm_eq_of_L1,ambient_norm,l1_norm]
  have hv : (fun z => |value (h.vector e) z|) =ᵐ[volume] fun z => |f z| :=
    (h.vector_ae e).mono fun z hz => congrArg abs hz
  refine add_le_add (add_le_add (integral_congr_ae hv).le (le_refl _))
    ((jet_norm_bound _).trans_eq ?_)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (size₂_version h.zero.coeFn_toLp).symm (size₂_version h.one.coeFn_toLp).symm)
      (size₂_version h.two.coeFn_toLp).symm

end PeriodicFronts

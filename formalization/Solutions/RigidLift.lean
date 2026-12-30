module
public import Solutions.SlopeOrder
public import Solutions.Sigmoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sobolev lift of a symmetric increasing front with decreasing right slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d t a l M ε : ℝ} {f g : ℝ → ℝ} {v : ST} {Y : ℝ → D d} {E : ℝ → ℝ}

theorem decreasing_right (h : ∀ x y : ℝ, |x| ≤ y → f (d+y) ≤ f (d+x)) {x : ℝ} (hx : d < x) :
    deriv f x ≤ 0 := by
  let g := fun z => f (max z d)
  have hg : Antitone g := by
    intro s t hst
    have hh := h (max s d - d) (max t d - d)
      (by rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
          exact sub_le_sub (max_le_max hst le_rfl) le_rfl)
    simpa only [g,add_sub_cancel] using hh
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact congrArg f (max_eq_left (le_of_lt hz)).symm
  rw [he.deriv_eq]
  exact hg.deriv_nonpos

theorem increasing_left (h : ∀ x y : ℝ, |x| ≤ y → f (d+y) ≤ f (d+x))
    (hs : ∀ x : ℝ, f (d-x) = f (d+x)) {x : ℝ} (hx : x < d) :
    0 ≤ deriv f x := by
  let g := fun z => f (min z d)
  have hg : Monotone g := by
    intro s t hst
    have hh := h (d - min t d) (d - min s d)
      (by rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
          exact sub_le_sub_left (min_le_min hst le_rfl) _)
    rw [← hs, ← hs (d-min t d),sub_sub_cancel,sub_sub_cancel] at hh
    exact hh
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact congrArg f (min_eq_left (le_of_lt hz)).symm
  rw [he.deriv_eq]
  exact hg.deriv_nonneg

theorem integrable_left_gradient (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, x < a → 0 ≤ g x) (hl : Tendsto f atBot (𝓝 l)) :
    IntegrableOn g (Iic a) := by
  have h : IntegrableOn (fun x => g (-x)) (Ioi (-a)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (g := fun x => -f (-x)) (l := -l)
    · intro x _
      have hh := ((hd (-x)).comp x (hasDerivAt_id' x).fun_neg).fun_neg
      exact hh.congr_deriv (by ring)
    · intro x hx
      exact hg _ (neg_lt.mp hx)
    exact (hl.comp tendsto_neg_atTop_atBot).neg
  have hi : IntegrableOn (fun x => g (-x)) (Ici (-a)) :=
    by rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact h
  simpa only [neg_neg] using hi.comp_neg_Iic

theorem integrable_halves (hl : IntegrableOn f (Iic d)) (hr : IntegrableOn f (Ioi d)) :
    Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := d), integrableOn_union]
  exact ⟨hl,hr⟩

theorem mem_two_of_uniform (hi : Integrable f) (hb : ∀ x, |f x| ≤ M) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hi.1]
  simp only [sq]
  exact hi.bdd_mul (c := M) hi.1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

theorem rigid_lift (hu : HasProfile ε Y v) (hr : SpatialRegular v) (ht : 0 < t)
    (hs : ∀ z, v t (d-z) = 1-v t (d+z)) (hp : ∀ z, 0 < spatialD v t z)
    (hh : ∀ x y : ℝ, |x| ≤ y → spatialD v t (d+y) ≤ spatialD v t (d+x)) :
    ∃ r : X d, base r = Y t ∧ Rigid r := by
  have hv := slope_symmetric (fun x => (hr.dx _ ht x).differentiableAt) hs
  have hl := hu.ends hr ht
  have hg := hu.slope_ends hr ht
  have ha : Integrable (spatialD v t) :=
    integrable_halves (integrable_left_gradient (a := d) (hr.dx _ ht) (fun x _ => (hp x).le) hl.1)
      (integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hr.dx _ ht x) (fun x _ => (hp x).le) hl.2)
  have hb : Integrable (spatialD (spatialD v) t) :=
    integrable_halves (integrable_left_gradient (a := d) (hr.dxx _ ht)
      (fun _ hx => increasing_left hh hv hx) hg.1)
      (integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hr.dxx _ ht x)
        (fun _ hx => decreasing_right hh hx) hg.2)
  obtain ⟨_,_,h₁⟩ := hr.one.uniform ht
  obtain ⟨_,_,h₂⟩ := hr.two.uniform ht
  obtain ⟨r,hr'⟩ := lift_smooth (hu.version t ht).symm (hr.contDiff ht)
    (mem_two_of_uniform ha h₁) (mem_two_of_uniform hb h₂)
  exact ⟨r,hr',v t,by rw [hr']; exact hu.version _ ht,hr.contDiff ht,hs,hp,
    fun _ hz => decreasing_right hh (lt_add_of_pos_right _ hz)⟩

theorem Plan.Prescribed.rigid (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] (fun z => ref (z-d))) (ht : 0 < t) :
    ∃ r : X d, base r = Y t ∧ Rigid r := by
  obtain ⟨h₁,h₂⟩ := h.ref_traces hε hi
  exact rigid_lift (h.hasProfile hε) (h.regular hε) ht
    ((h.equation hε).symmetric hε (continuousOn_const.mul h.field_cont) h₁ ht)
    (h.slope_pos hε h₂ ht) (fun _ _ hxy => h.slope_order hε hi ht hxy)

end PeriodicFronts

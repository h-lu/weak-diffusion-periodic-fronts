module
public import Solutions.SectionSeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform convergence of the initial slopes for the auxiliary section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {E : ℝ → ℝ} {Y : ℝ → D d} {M : ℝ}

theorem Front.slope_uc (hp : Front p) : UniformContinuous (deriv (frontN p)) := by
  apply hp.slope.uniformContinuous_of_tendsto_cocompact (x := 0)
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  have ht : Tendsto (deriv (frontN p)) atTop (𝓝 0) := by
    have he := hp.ends.2.sub (hp.ends.2.comp (tendsto_atTop_add_const_right atTop (-1)
      tendsto_id))
    rw [sub_self] at he
    refine squeeze_zero' (Eventually.of_forall fun x => (hp.pos x).le) ?_ he
    filter_upwards [eventually_gt_atTop (d+1)] with x hx
    obtain ⟨y,hy,hh⟩ := exists_hasDerivAt_eq_slope (frontN p) (deriv (frontN p))
      (show x + -1 < x by linarith) hp.diff.continuous.continuousOn
      (fun z _ => (hp.diff z).hasDerivAt)
    have hu := hp.order (y-d) (x-d) (by
      rw [abs_of_pos (show 0 < y-d by linarith only [hx,hy.1])]
      linarith only [hy.2])
    rw [add_sub_cancel,add_sub_cancel,hh,show x-(x + -1) = 1 by ring,div_one] at hu
    exact hu
  refine ⟨?_,ht⟩
  have hr : Tendsto (fun x => d+(d-x)) atBot atTop :=
    tendsto_atTop.mpr fun y => (eventually_le_atBot (2*d-y)).mono fun x hx => by linarith
  apply (ht.comp hr).congr
  intro x
  rw [Function.comp_apply,← slope_symmetric hp.diff hp.reflect,sub_sub_cancel]

theorem heat_trace_uc (hε : 0 < ε) (hf : UniformContinuous f) (hb : ∀ x, |f x| ≤ M) :
    UniformTrace (fun t => sweep (kernel ε t) f) f := by
  intro δ hδ
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp hf (δ/2) (half_pos hδ)
  let L := (2*M)/r
  have hM := (abs_nonneg _).trans (hb 0)
  have hl (x z : ℝ) : |f (x-z) - f x| ≤ δ/2+L*|z| := by
    rcases lt_or_ge |z| r with hz|hz
    · have h := hu (a := x-z) (b := x) (by simpa [Real.dist_eq] using hz)
      rw [Real.dist_eq] at h
      exact h.le.trans (le_add_of_nonneg_right (by unfold L; positivity))
    have h := mul_le_mul_of_nonneg_left hz (show 0 ≤ L by unfold L; positivity)
    rw [show L*r = 2*M from div_mul_cancel₀ _ hr.ne'] at h
    linarith only [h,hδ,(abs_sub _ _).trans (add_le_add (hb (x-z)) (hb x))]
  have h₁ : Continuous (fun t => δ/2+L * (2*ε*heatCost ε * √t)) := by fun_prop
  have h₂ := (h₁.tendsto 0).eventually_lt_const
    (show δ/2+L * (2*ε*heatCost ε * √(0:ℝ)) < δ by simpa using half_lt_self hδ)
  filter_upwards [self_mem_nhdsWithin,h₂.filter_mono nhdsWithin_le_nhds] with t ht ha
  intro x
  have hp : 0 < t := ht
  have hi : Integrable (fun z => kernel ε t z * f (x-z)) :=
    by simpa only [one_mul] using bounded_product (heat_int hε hp) hf.continuous hb 1 x
  have hj := (heat_int hε hp).mul_const (f x)
  have hk : Integrable (fun z => |z| * kernel ε t z) := by
    refine (heat_moment_int hε hp).abs.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [abs_mul,abs_of_pos (heat_pos hε hp _)]
  have he : (∫ z, kernel ε t z * f x) = f x := by
    rw [integral_mul_const,heat_mass hε hp,one_mul]
  have hd : (∫ z, δ/2 * kernel ε t z) = δ/2 := by
    rw [integral_const_mul,heat_mass hε hp,mul_one]
  refine le_trans ?_ ha.le
  rw [sweep_flip,← he,← integral_sub hi hj,← heat_first_moment hε hp,
    ← integral_const_mul,← hd,← integral_add ((heat_int hε hp).const_mul _) (hk.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs
    (((heat_int hε hp).const_mul _).add (hk.const_mul _)) fun z => ?_)
  change |kernel ε t z * f (x-z) - kernel ε t z * f x| ≤
    δ/2*kernel ε t z + L*(|z| * kernel ε t z)
  rw [← mul_sub,abs_mul,abs_of_pos (heat_pos hε hp z)]
  linarith only [mul_le_mul_of_nonneg_left (hl x z) (heat_pos hε hp z).le]


theorem Plan.Prescribed.slope_trace_uc {K : ℝ} (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] f) (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hb : ∀ x, |f x| ≤ M) (hd' : ∀ x, |g x| ≤ K)
    (hl : UniformContinuous g) :
    UniformTrace (spatialD (scalarN ε Y)) g := by
  have hf := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hK := (abs_nonneg _).trans (hd' 0)
  have hc : ContinuousOn (coeff Y) (Ici 0) :=
    continuousOn_const.mul ((continuous_field d).comp_continuousOn h.1)
  obtain ⟨L,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono
    (show Icc 0 1 ⊆ Ici 0 from Icc_subset_Ici_self))
  have hL := (norm_nonneg _).trans (hm 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨T,hT,hT',hs⟩ := short_sqrt (2*heatCost ε*L) zero_lt_one
  have hA : ∀ r ∈ Ioc 0 T, |coeff Y r| ≤ L := fun r hr => by
    rw [← Real.norm_eq_abs]
    exact hm r ⟨hr.1.le,hr.2.trans hT'⟩
  have hw := fun {r : ℝ} (hr : r ∈ Ioc 0 T) =>
    h.initial_lip hε hi hf hb hK (slope_bound hd hd') hL hA hs hr
  apply UniformTrace.of_error (heat_trace_uc hε hl hd')
  intro δ hδ
  have h₀ : Continuous (fun t => heatCost ε * (2*√t) * (L*(2*K))) := by fun_prop
  have h₁ := (h₀.tendsto 0).eventually_lt_const
    (show heatCost ε * (2*√(0:ℝ)) * (L*(2*K)) < δ by simpa using hδ)
  filter_upwards [Ioo_mem_nhdsGT hT,h₁.filter_mono nhdsWithin_le_nhds] with t ht ht'
  intro x
  let w := fun y => scalarN ε Y t y - sweep (kernel ε t) f y
  have he : ∀ y, w y = drift ε (ambientPath Y) t y := by
    intro y
    unfold w
    rw [scalarN_formula hi,add_sub_cancel_left]
  have hu : ∀ x y, |w y - w x| ≤ heatCost ε * (2*√t) * (L*(2*K)) * |y-x| := by
    intro x y
    rw [he,he,mul_assoc _ (L*(2*K)),mul_assoc L]
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2.le
    exact h.drift_increment hε ht.1 (fun _ hr => hA _ (hsub hr)) x y
      (fun r hr z => by simpa using hw (hsub hr) (x-z) (y-z))
  have hp := heatCost_pos hε
  exact (derivative_bound (by positivity) hu
    (((h.regular hε).dx t ht.1 x).fun_sub
      (sweep_deriv_right (heat_int hε ht.1) hd hg hb hd' x))).trans ht'.le


theorem Front.traces (hp : Front p) (h : Prescribed ε E Y) (hε : 0 < ε) (hi : Y 0 = p) :
    UniformTrace (scalarN ε Y) (frontN p) ∧
    UniformTrace (spatialD (scalarN ε Y)) (deriv (frontN p)) := by
  have hv : density (Y 0) =ᵐ[volume] frontN p := hi.symm ▸ hp.version.symm
  have hb (x : ℝ) : |frontN p x| ≤ 1 := by
    rw [abs_of_pos (hp.interior x).1]
    exact (hp.interior x).2.le
  exact ⟨h.uniform_trace hε hv hp.diff.continuous hb hp.lip,
    h.slope_trace_uc hε hv (fun x => (hp.diff x).hasDerivAt)
      hp.slope hb hp.max_slope hp.slope_uc⟩

end PeriodicFronts


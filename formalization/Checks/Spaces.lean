module
public import Statement
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith

/-!
# Verification of the data and distance conventions

These are representation lemmas, independent of any existence or stability claim.
-/

public section
namespace PeriodicFronts
open Filter Set MeasureTheory
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
variable {d : ℝ}

theorem step_measurable : Measurable step := by
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem density_measurable (q : D d) : Measurable (density q) := by
  exact step_measurable.add (Lp.stronglyMeasurable q.val.fst).measurable

theorem data_range (q : D d) : ∀ᵐ x : ℝ, density q x ∈ Icc (0 : ℝ) 1 :=
  q.property.1

theorem excess_eq (q : D d) : (fun x => density q x - step x) = q.val.fst := by
  funext x
  exact add_sub_cancel_left _ _

theorem excess_integrable (q : D d) : Integrable (fun x => density q x - step x) := by
  rw [excess_eq]
  exact memLp_one_iff_integrable.mp (Lp.memLp _)

theorem signed_mass (q : D d) : (∫ x, density q x - step x) = -d := by
  rw [excess_eq]
  exact q.property.2

/-- No extra constraint is imposed by storing n − H₀ in L¹. -/
theorem data_iff (n : ℝ → ℝ) (E : ℝ) :
    (∃ q : D d, density q =ᵐ[volume] n ∧ field q = E) ↔
    (∀ᵐ x : ℝ, n x ∈ Icc (0 : ℝ) 1) ∧ Integrable (fun x => n x - step x) ∧
      (∫ x, n x - step x) = -d := by
  constructor
  · rintro ⟨q, hq, _⟩
    have hd : (fun x => density q x - step x) =ᵐ[volume] (fun x => n x - step x) :=
      hq.sub (EventuallyEq.refl _ _)
    refine ⟨?_, (excess_integrable q).congr hd, (integral_congr_ae hd.symm).trans (signed_mass q)⟩
    filter_upwards [data_range q, hq] with x hx h using h ▸ hx
  · rintro ⟨hb, hi, hm⟩
    let f := fun x => n x - step x
    have hf : MemLp f 1 volume := memLp_one_iff_integrable.mpr hi
    let a : Ambient := WithLp.toLp 1 (hf.toLp f, E)
    have heq : (fun x => step x + a.fst x) =ᵐ[volume] n := by
      filter_upwards [hf.coeFn_toLp] with x hx
      change step x + hf.toLp f x = n x
      rw [hx]
      exact add_sub_cancel _ _
    have ha : ∀ᵐ x : ℝ, step x + a.fst x ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [heq, hb] with x hx h using hx.symm ▸ h
    exact ⟨⟨a, ha, (integral_congr_ae hf.coeFn_toLp).trans hm⟩, heq, rfl⟩

/-- Equality of physical states is a.e. equality of densities and exact field equality. -/
theorem data_ext {q r : D d} (hn : density q =ᵐ[volume] density r) (hE : field q = field r) :
    q = r := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  refine Prod.ext (Lp.ext ?_) hE
  filter_upwards [hn] with x hx using add_left_cancel hx

/-- The observation integral cannot silently fall back to zero on a nonintegrable input. -/
theorem observe_integrable (q : D d) : IntegrableOn (density q) (Iio 0) := by
  refine (excess_integrable q).integrableOn.congr_fun ?_ measurableSet_Iio
  intro x hx
  simp [step, not_lt.mpr (le_of_lt (show x < 0 from hx))]

theorem weak_unique {u v w : L2} (hv : WeakDx u v) (hw : WeakDx u w) : v = w := by
  apply Lp.ext
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp v).locallyIntegrable (by norm_num))
    ((Lp.memLp w).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hK
  exact (hv φ hφ hK).trans (hw φ hφ hK).symm

/-- There is no choice of a second jet above the same a.e. class. -/
theorem graph_unique {q : D d} {u v : Jet} (hu : SobolevGraph q u) (hv : SobolevGraph q v) :
    u = v := by
  have h₀ : u.fst = v.fst := Lp.ext (hu.1.trans hv.1.symm)
  have h₁ : u.snd.fst = v.snd.fst := weak_unique (h₀ ▸ hu.2.1) hv.2.1
  have h₂ : u.snd.snd = v.snd.snd := weak_unique (h₁ ▸ hu.2.2) hv.2.2
  exact WithLp.ofLp_injective 2 (Prod.ext h₀ (WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)))

theorem base_injective : Function.Injective (base (d := d)) := by
  intro x y h
  have hx : SobolevGraph (base x) (jet x) := x.property
  have hy : SobolevGraph (base y) (jet y) := y.property
  exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext h (graph_unique (h ▸ hx) hy)))

/-- Exact H² graph condition for belonging to X. -/
theorem regular_iff (q : D d) :
    (∃ x : X d, base x = q) ↔ ∃ u v w : L2,
      (u : ℝ → ℝ) =ᵐ[volume] (fun z => density q z - ref z) ∧ WeakDx u v ∧ WeakDx v w := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(jet x).fst, (jet x).snd.fst, (jet x).snd.snd, x.property⟩
  · rintro ⟨u, v, w, h⟩
    exact ⟨⟨WithLp.toLp 1 (q, WithLp.toLp 2 (u, WithLp.toLp 2 (v, w))), h⟩, rfl⟩

theorem difference_eq (q r : D d) (z : ℝ) :
    density q z - density r z = q.val.fst z - r.val.fst z :=
  add_sub_add_left_eq_sub _ _ _

theorem difference_integrable (q r : D d) : Integrable (fun z => density q z - density r z) := by
  simp_rw [difference_eq]
  exact (memLp_one_iff_integrable.mp (Lp.memLp q.val.fst)).sub
    (memLp_one_iff_integrable.mp (Lp.memLp r.val.fst))

theorem dist_data (q r : D d) :
    dist q r = (∫ z, |density q z - density r z|) + |field q - field r| := by
  rw [Subtype.dist_eq, WithLp.prod_dist_eq_of_L1, Real.dist_eq, dist_eq_norm,
    MeasureTheory.L1.norm_eq_integral_norm]
  refine congrArg (fun a => a + |field q - field r|) (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub q.val.fst r.val.fst] with z hz
  rw [hz, Pi.sub_apply, Real.norm_eq_abs, difference_eq]

theorem dist_regular (x y : X d) :
    dist x y = dist (base x) (base y) + dist (jet x) (jet y) := by
  rw [Subtype.dist_eq, WithLp.prod_dist_eq_add (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  rfl

/-- Squared Sobolev distance really is the sum for orders 0, 1 and 2. -/
theorem jet_dist_sq (u v : Jet) :
    dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd.fst v.snd.fst ^ 2 +
      dist u.snd.snd v.snd.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity),
    WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), add_assoc]

theorem hDist_nonneg (x y : X d) : 0 ≤ hDist x y :=
  add_nonneg dist_nonneg (abs_nonneg _)

theorem dist_as_sum (x y : X d) :
    dist x y = hDist x y + ∫ z, |deltaN x y z| := by
  rw [dist_regular, dist_data]
  unfold hDist deltaN
  ac_rfl

/-- Equality of [0] from the integral definition and the inherited X metric. -/
theorem weight_zero (x y : X d) : weighted (moment d 0) x y = ENNReal.ofReal (dist x y) := by
  have h : Integrable (fun z => |deltaN x y z|) := (difference_integrable (base x) (base y)).abs
  have h' : 0 ≤ᵐ[volume] (fun z => |deltaN x y z|) := Eventually.of_forall fun _ => abs_nonneg _
  rw [dist_as_sum, ENNReal.ofReal_add (hDist_nonneg _ _) (integral_nonneg_of_ae h'),
    ofReal_integral_eq_lintegral_ofReal h h']
  simp [weighted, moment]

theorem tail_integrable (ν rate t : ℝ) (x y : X d) : Integrable (tail ν rate t x y) := by
  have h : Integrable (fun z => |deltaN x y z|) := (difference_integrable (base x) (base y)).abs
  have hc : Continuous (fun z : ℝ => min 1 (Real.exp (ν * |z - d| - rate * t))) := by fun_prop
  refine h.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact min_le_left _ _

end PeriodicFronts

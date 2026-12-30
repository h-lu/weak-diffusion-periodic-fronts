module
public import Checks.Conventions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissible perturbations in the regular slice

Tests of the input classes in Theorem 1.3. The constructions work before any
flow is chosen. In particular they say nothing about how the data evolve.
-/

public section
namespace PeriodicFronts
open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
variable {d : ℝ}

theorem test_integrable (u : L2) {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => φ x * u x) :=
  ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hk

private theorem pairing (u v : L2) (a : ℝ) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ z, φ z * (a • v + u) z) = a * (∫ z, φ z * v z) + ∫ z, φ z * u z := by
  have he : (fun z => φ z * (a • v + u) z) =ᵐ[volume]
      (fun z => a * (φ z * v z) + φ z * u z) := by
    filter_upwards [Lp.coeFn_add (a • v) u, Lp.coeFn_smul a v] with z hz hv
    rw [hz, Pi.add_apply, hv, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae he, integral_add ((test_integrable v hc hk).const_mul _)
    (test_integrable u hc hk), integral_const_mul]

theorem weak_affine {u v s t : L2} (hu : WeakDx u v) (hs : WeakDx s t) (a : ℝ) :
    WeakDx (a • s + u) (a • t + v) := by
  intro φ hc hk
  rw [pairing v t a hc.continuous hk, pairing u s a (hc.continuous_deriv (by simp)) hk.deriv,
    hu φ hc hk, hs φ hc hk]
  ring

private theorem realize_jet {x : X d} {n : ℝ → ℝ} (hn : density (base x) =ᵐ[volume] n)
    (a E : ℝ) {g : ℝ → ℝ} {J : Jet}
    (hJ : (J.fst : ℝ → ℝ) =ᵐ[volume] g) (h₁ : WeakDx J.fst J.snd.fst)
    (h₂ : WeakDx J.snd.fst J.snd.snd) (hi : Integrable g) (hm : (∫ z, g z) = 0)
    (hr : ∀ᵐ z : ℝ, n z + a * g z ∈ Icc (0 : ℝ) 1) :
    ∃ y : X d, deltaN y x =ᵐ[volume] (fun z => a * g z) ∧
      field (base y) = E ∧ jet y = a • J + jet x := by
  have hd : (fun z => n z + a * g z - step z) =ᵐ[volume]
      (fun z => density (base x) z - step z + a * g z) := by
    filter_upwards [hn] with z hz
    rw [hz]
    ring
  have hi' := (excess_integrable (base x)).add (hi.const_mul a)
  have hm' : (∫ z, n z + a * g z - step z) = -d := by
    rw [integral_congr_ae hd, integral_add (excess_integrable _) (hi.const_mul a),
      signed_mass, integral_const_mul, hm, mul_zero, add_zero]
  obtain ⟨q, hq, he⟩ := (data_iff (d := d) (fun z => n z + a * g z) E).mpr
    ⟨hr, hi'.congr hd.symm, hm'⟩
  let J' := a • J + jet x
  have h₀ : (J'.fst : ℝ → ℝ) =ᵐ[volume] (fun z => density q z - ref z) := by
    have hx : SobolevGraph (base x) (jet x) := x.property
    filter_upwards [Lp.coeFn_add (a • J.fst) (jet x).fst, Lp.coeFn_smul a J.fst, hJ, hx.1,
      hq, hn] with z ha hb hj hx' hq' hn'
    change (a • J.fst + (jet x).fst) z = _
    rw [ha, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul, hj, hx', hq', hn']
    ring
  have hj' : SobolevGraph q J' :=
    ⟨h₀, weak_affine x.property.2.1 h₁ a, weak_affine x.property.2.2 h₂ a⟩
  refine ⟨⟨WithLp.toLp 1 (q, J'), hj'⟩, ?_, he, rfl⟩
  change (fun z => density q z - density (base x) z) =ᵐ[volume] _
  filter_upwards [hq, hn] with z hz h
  rw [hz, h, add_sub_cancel_left]

/-- At every regular point the field alone may be changed by any amount.
The exact distance is independent of the weight. -/
theorem field_variation (x : X d) (e : ℝ) :
    ∃ y : X d, density (base y) =ᵐ[volume] density (base x) ∧
      field (base y) = field (base x) + e ∧ dist y x = |e| ∧
      ∀ W : ℝ → ℝ, weighted W y x = ENNReal.ofReal |e| := by
  let q : D d := ⟨WithLp.toLp 1 ((base x).val.fst, field (base x) + e), (base x).property⟩
  let y : X d := ⟨WithLp.toLp 1 (q, jet x), x.property⟩
  have hn : ∀ z, deltaN y x z = 0 := fun z => sub_self _
  have h : hDist y x = |e| := by
    change dist (jet x) (jet x) + |field (base x) + e - field (base x)| = |e|
    rw [dist_self, zero_add, add_sub_cancel_left]
  refine ⟨y, EventuallyEq.refl _ _, rfl, ?_, ?_⟩
  · simp [dist_as_sum, hn, h]
  · intro W
    simp [weighted, hn, h]

/-- A smooth compactly supported direction of exact mass zero and value one
at the origin. It is the difference of two translates of the same bump. -/
theorem balanced_direction : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    (∫ z, g z) = 0 ∧ g 0 = 1 ∧ ∀ z, |g z| ≤ 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hk := b.hasCompactSupport
  let c := fun z => b (z - 4)
  have hc : ContDiff ℝ ∞ c := hb.comp (contDiff_id.sub contDiff_const)
  have hl : HasCompactSupport c := hk.comp_homeomorph (Homeomorph.subRight 4)
  refine ⟨(b : ℝ → ℝ) - c, hb.sub hc, hk.sub hl, ?_, ?_, ?_⟩
  · rw [integral_sub' (hb.continuous.integrable_of_hasCompactSupport hk)
      (hc.continuous.integrable_of_hasCompactSupport hl)]
    exact sub_eq_zero.mpr (integral_sub_right_eq_self (b : ℝ → ℝ) 4).symm
  · change b 0 - b (0 - 4) = 1
    rw [b.one_of_mem_closedBall (by simp [b]), b.zero_of_le_dist (by norm_num [b, Real.dist_eq])]
    norm_num
  · intro z
    change |b z - b (z - 4)| ≤ 1
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ b.nonneg |>.trans b.le_one,
      sub_le_self _ b.nonneg |>.trans b.le_one⟩

private theorem smooth_jet {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    ∃ J : Jet, (J.fst : ℝ → ℝ) =ᵐ[volume] g ∧
      WeakDx J.fst J.snd.fst ∧ WeakDx J.snd.fst J.snd.snd := by
  obtain ⟨h₀, h₁⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨h₂, h₃⟩ := contDiff_infty_iff_deriv.mp h₁
  have u : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hk
  have v : MemLp (deriv g) 2 volume := h₁.continuous.memLp_of_hasCompactSupport hk.deriv
  have w : MemLp (deriv (deriv g)) 2 volume :=
    h₃.continuous.memLp_of_hasCompactSupport hk.deriv.deriv
  exact ⟨WithLp.toLp 2 (u.toLp g, WithLp.toLp 2 (v.toLp _, w.toLp _)),
    u.coeFn_toLp, weak_of_deriv u v (fun z => (h₀ z).hasDerivAt) h₁.continuous,
    weak_of_deriv v w (fun z => (h₂ z).hasDerivAt) h₃.continuous⟩

theorem dist_le_weighted (x y : X d) {W : ℝ → ℝ} (hW : ∀ z, 1 ≤ W z) :
    ENNReal.ofReal (dist x y) ≤ weighted W x y := by
  rw [← weight_zero]
  refine add_le_add le_rfl (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
  simp only [moment, Real.rpow_zero, one_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (hW z)

/-- At any continuous strictly interior regular density, arbitrarily small balls
for each continuous weight ≥ 1 contain *different densities* of exactly the same
mass and field. The perturbation is a nonzero compactly supported smooth function. -/
theorem density_variation (x : X d) {n : ℝ → ℝ} (hc : Continuous n)
    (hn : density (base x) =ᵐ[volume] n) (hp : ∀ z, 0 < n z ∧ n z < 1)
    {W : ℝ → ℝ} (hw : Continuous W) (hW : ∀ z, 1 ≤ W z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : X d, field (base y) = field (base x) ∧ 0 < dist y x ∧ dist y x < δ ∧
      weighted W y x < ENNReal.ofReal δ ∧
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (∫ z, f z) = 0 ∧ f 0 ≠ 0 ∧ deltaN y x =ᵐ[volume] f := by
  obtain ⟨g, hg, hk, hm, h₀, hb⟩ := balanced_direction
  obtain ⟨J,hJ,h₁,h₂⟩ := smooth_jet hg hk
  have hK : IsCompact (tsupport g) := hk
  obtain ⟨m, hmpos, hmin⟩ := hK.exists_forall_le'
    (hc.min (continuous_const.sub hc)).continuousOn
    (a := (0 : ℝ)) (fun z _ => lt_min (hp z).1 (sub_pos.mpr (hp z).2))
  let f := fun z => W z * |g z|
  have hwp : ∀ z, 0 ≤ W z := fun z => zero_le_one.trans (hW _)
  have hi : Integrable f :=
    (hw.mul hg.continuous.abs).integrable_of_hasCompactSupport hk.abs.mul_left
  have hf : 0 ≤ ∫ z, f z := integral_nonneg fun z => mul_nonneg (hwp _) (abs_nonneg _)
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hmpos
    (show 0 < δ / (1 + ‖J‖ + ∫ z, f z) by positivity))
  have ha₁ := (lt_min_iff.mp ha').1
  have ha₂ := (lt_div_iff₀ (show 0 < 1 + ‖J‖ + ∫ z, f z by positivity)).mp (lt_min_iff.mp ha').2
  have hr : ∀ᵐ z : ℝ, n z + a * g z ∈ Icc (0 : ℝ) 1 := by
    refine Eventually.of_forall fun z => ?_
    by_cases h : z ∈ tsupport g
    · obtain ⟨hm₁, hm₂⟩ := le_min_iff.mp (hmin z h)
      change m ≤ 1 - n z at hm₂
      have hq : |a * g z| ≤ a := by
        rw [abs_mul, abs_of_pos ha]
        exact mul_le_of_le_one_right ha.le (hb z)
      obtain ⟨hl, hu⟩ := abs_le.mp hq
      constructor <;> linarith
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, add_zero]
      exact ⟨(hp z).1.le, (hp z).2.le⟩
  obtain ⟨y, hy, he, hj⟩ := realize_jet hn a (field (base x)) hJ h₁ h₂
    (hg.continuous.integrable_of_hasCompactSupport hk) hm hr
  have hdist : hDist y x = a * ‖J‖ := by
    rw [hDist, hj, he, dist_add_self_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    simp
  have hsmall : weighted W y x < ENNReal.ofReal δ := by
    have hg' : (fun z => W z * |deltaN y x z|) =ᵐ[volume] (fun z => a * f z) := by
      filter_upwards [hy] with z hz
      rw [hz, abs_mul, abs_of_pos ha]
      unfold f
      ring
    have hi' := (hi.const_mul a).congr hg'.symm
    have hfin := (weighted_finite hw.measurable hwp y x).mpr hi'
    rw [← ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_lt_ofReal_iff hδ,
      weighted_value hw.measurable hwp y x hfin, hdist, integral_congr_ae hg', integral_const_mul]
    nlinarith
  have hneq : y ≠ x := by
    rintro rfl
    have he' : (fun z => a * g z) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
      filter_upwards [hy] with z hz using hz.symm.trans (sub_self _)
    have hzero := (Continuous.ae_eq_iff_eq volume (continuous_const.mul hg.continuous)
      continuous_const).mp he'
    have hh := congrFun hzero 0
    simp [h₀, ha.ne'] at hh
  refine ⟨y, he, dist_pos.mpr hneq,
    (ENNReal.ofReal_lt_ofReal_iff hδ).mp ((dist_le_weighted _ _ hW).trans_lt hsmall),
    hsmall, fun z => a * g z, contDiff_const.mul hg, hk.mul_left, ?_, ?_, hy⟩
  · rw [integral_const_mul, hm, mul_zero]
  · simp [h₀, ha.ne']

/-- An unconditional pair of distinct densities in each regular slice, with no
choice of field or positive weighted radius excluded. -/
theorem distinct_regular_pair (d E : ℝ) {W : ℝ → ℝ} (hw : Continuous W)
    (hW : ∀ z, 1 ≤ W z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x y : X d, field (base x) = E ∧ field (base y) = E ∧
      0 < dist y x ∧ dist y x < δ ∧ weighted W y x < ENNReal.ofReal δ := by
  obtain ⟨x, hx, he⟩ := smooth_data d E
  obtain ⟨y, hy, hp, hs, hw', _⟩ :=
    density_variation x (ref_cont.comp (continuous_id'.sub continuous_const)) hx
      (fun _ => ref_bounds _) hw hW hδ
  exact ⟨x, y, he, hy.trans he, hp, hs, hw'⟩

end PeriodicFronts

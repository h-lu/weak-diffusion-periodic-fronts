module
public import Solutions.Sigmoid
public import Solutions.ScalarRoots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibria of the classical coupled equation

Reduction (3.1) in both directions, followed by the steady column of Theorem 1.2.
Constancy of an a.e. class implies constancy of its continuous representative.
The vanishing of the steady flux is recovered using only the prescribed end
limit and the mean value theorem on unit intervals.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η : ℝ}

/-- The field and density laws extracted from a stationary X trajectory. -/
theorem equilibrium_equations (hη : 0 < η) {q : X d} (hq : q ∈ equilibria d ε η) :
    R (field (base q)) = observe (base q) ∧
    ∃ n : ℝ → ℝ, density (base q) =ᵐ[volume] n ∧ ContDiff ℝ 2 n ∧
      Tendsto n atBot (𝓝 0) ∧ Tendsto n atTop (𝓝 1) ∧ (∀ x, n x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x, F (field (base q)) * ((1 - 2*n x) * deriv n x) + ε * deriv (deriv n) x = 0 := by
  obtain ⟨_, _, he, n, _, _, _, _, hn⟩ := hq
  have hs := (he 0 (mem_univ _)).unique (hasDerivAt_const _ (field (base q)))
  change feedback (base q) / η = 0 at hs
  rw [feedback, beta, div_eq_zero_iff] at hs
  obtain ⟨h₀,hc,hl,hr,hp⟩ := hn 0 (mem_univ _)
  have hconst : ∀ t, n t = n 0 := by
    intro t
    obtain ⟨hte, htc, _⟩ := hn t (mem_univ _)
    exact Measure.eq_of_ae_eq (hte.trans h₀.symm) htc.continuous hc.continuous
  refine ⟨?_, n 0, h₀.symm, hc, hl, hr, fun x => (hp x).1, ?_⟩
  · linarith [hs.resolve_right hη.ne']
  intro x
  have heq : (fun t => n t x) = fun _ => n 0 x :=
    funext fun t => congrFun (hconst t) x
  exact (hp x).2.unique (heq.symm ▸ hasDerivAt_const 0 (n 0 x))

/-- The spatial first integral on the full line. -/
theorem stationary_flux {n : ℝ → ℝ} {a : ℝ} (hn : ContDiff ℝ 2 n)
    (hr : Tendsto n atTop (𝓝 1))
    (h : ∀ x, a * ((1 - 2*n x) * deriv n x) + ε * deriv (deriv n) x = 0) :
    ∀ x, a * (n x * (1-n x)) + ε * deriv n x = 0 := by
  let j := fun x => a * (n x * (1-n x)) + ε * deriv n x
  have dn := hn.differentiable (by norm_num)
  have dn' := (show ContDiff ℝ 1 (deriv n) from hn.deriv').differentiable (by norm_num)
  have dj : ∀ x, HasDerivAt j 0 x := by
    intro x
    have d₁ := (dn x).hasDerivAt
    have d₂ := (dn' x).hasDerivAt
    apply (((d₁.fun_mul (d₁.const_sub 1)).const_mul a).fun_add (d₂.const_mul ε)).congr_deriv
    linarith only [h x]
  have hj := is_const_of_deriv_eq_zero (f := j)
    (fun x => (dj x).differentiableAt) (fun x => (dj x).deriv)
  have hm : ∀ r : ℝ, ∃ c ∈ Ioo r (r+1), deriv n c = n (r+1) - n r := by
    intro r
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope n (deriv n)
      (show r < r+1 by linarith) hn.continuous.continuousOn (fun x _ => (dn x).hasDerivAt)
    exact ⟨c, hc, by simpa using he⟩
  choose c hc he using hm
  have ht : Tendsto c atTop atTop := tendsto_atTop_mono (fun r => (hc r).1.le) tendsto_id
  have hc' : Tendsto (fun r => n (c r)) atTop (𝓝 1) := hr.comp ht
  have hd : Tendsto (fun r => deriv n (c r)) atTop (𝓝 0) := by
    simp_rw [he]
    simpa [Function.comp_def] using
      (hr.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hr
  have hz : Tendsto (fun r => j (c r)) atTop (𝓝 0) := by
    simpa [j] using ((hc'.mul (hc'.const_sub 1)).const_mul a).add (hd.const_mul ε)
  intro x
  exact tendsto_nhds_unique (f := fun r => j (c r))
    ((tendsto_const_nhds (x := j x)).congr fun r => hj x (c r)) hz

/-- Uniqueness with one value prescribed, via a continuous integrating factor. -/
theorem sigmoid_unique {n : ℝ → ℝ} {k b : ℝ} (hb : n b = 1/2)
    (hd : ∀ x, HasDerivAt n (k * n x * (1-n x)) x) : n = sigmoid k b := by
  let m := sigmoid k b
  let p := fun x => k * (n x + m x - 1)
  let w := fun x => exp (∫ t in b..x, p t) * (n x - m x)
  have hc : Continuous n := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hp : Continuous p :=
    continuous_const.mul ((hc.add (sigmoid_cont k b)).sub continuous_const)
  have hw : ∀ x, HasDerivAt w 0 x := by
    intro x
    have hi := intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable b x)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
    apply (hi.exp.fun_mul ((hd x).fun_sub (sigmoid_hasDerivAt k b x))).congr_deriv
    unfold p m
    ring
  funext x
  have he := is_const_of_deriv_eq_zero (f := w)
    (fun z => (hw z).differentiableAt) (fun z => (hw z).deriv) x b
  have hz : w b = 0 := by simp [w, m, hb, sigmoid_center]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (he.trans hz)).resolve_left (exp_ne_zero _))

/-- The two end limits force the correct sign of the drift. The conserved
excess then fixes the centre of the logistic solution. -/
theorem equilibrium_profile (hε : 0 < ε) (hη : 0 < η)
    {q : X d} (hq : q ∈ equilibria d ε η) :
    let A := -F (field (base q))
    0 < A ∧ density (base q) =ᵐ[volume] sigmoid (A/ε) d := by
  obtain ⟨_, n, hn, hc, hl, hr, hp, h⟩ := equilibrium_equations hη hq
  let A := -F (field (base q))
  let k := A/ε
  have hflux := stationary_flux hc hr h
  have hd : ∀ x, HasDerivAt n (k*n x*(1-n x)) x := by
    intro x
    refine (hc.differentiable (by norm_num) x).hasDerivAt.congr_deriv ?_
    unfold k A
    field_simp
    linarith only [hflux x]
  obtain ⟨u, hu⟩ := (hl.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)).exists
  obtain ⟨v, hv, hv'⟩ := ((hr.eventually_const_lt (show (1 : ℝ)/2 < 1 by norm_num)).and
    (eventually_gt_atTop u)).exists
  have hA : 0 < A := by
    by_contra! ha
    have hk : k ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hε.le
    have hant : Antitone n := by
      refine antitone_of_deriv_nonpos (hc.differentiable (by norm_num)) ?_
      intro x
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk (hp x).1)
        (sub_nonneg.mpr (hp x).2)
    exact (hu.trans hv).not_ge (hant hv'.le)
  obtain ⟨b, hb⟩ := intermediate_value_univ u v hc.continuous ⟨hu.le, hv.le⟩
  have hk : 0 < k := div_pos hA hε
  have hs : density (base q) =ᵐ[volume] sigmoid k b := (sigmoid_unique hb hd) ▸ hn
  have hem : -d = -b :=
    (signed_mass _).symm.trans ((integral_congr_ae (hs.sub (EventuallyEq.refl _ step))).trans
      (sigmoid_mass hk b).2)
  exact ⟨hA, (show b = d by linarith) ▸ hs⟩



theorem logistic_iff {A : ℝ} {q : X d} :
    Logistic ε A q ↔ field (base q) = -A/7 ∧
      density (base q) =ᵐ[volume] sigmoid (A/ε) d := by
  rw [Logistic, funext (sigmoid_eq (A/ε) d)]

theorem logistic_sensor (hε : 0 < ε) {A : ℝ} (hA : 0 < A) {q : X d}
    (hq : Logistic ε A q) :
    observe (base q) = floorS d + 4*ε/A * log (1 + exp (-A*|d|/ε)) := by
  rw [sigmoid_sensor (div_pos hA hε) (logistic_iff.mp hq).2,
    show 4/(A/ε) = 4*ε/A by rw [div_div_eq_mul_div], show -(A/ε)*|d| = -A*|d|/ε by ring]

/-- A scalar root supplies an actual classical stationary solution on ℝ. -/
theorem logistic_equilibrium (hε : 0 < ε) {A : ℝ} (hr : A ∈ roots d ε)
    {q : X d} (hq : Logistic ε A q) : q ∈ equilibria d ε η := by
  let k := A/ε
  let n := sigmoid k d
  have hk : 0 < k := div_pos hr.1 hε
  have hf : feedback (base q) = 0 := by
    rw [feedback, hq.1, logistic_sensor hε hr.1 hq, hr.2, sub_self, mul_zero]
  have he : electric (fun _ => q) = fun _ => field (base q) := rfl
  have hs : F (field (base q)) = -A := by rw [hq.1, F]; ring
  have hv : ∀ x, F (field (base q)) * ((1-2*n x)*deriv n x) + ε * deriv (deriv n) x = 0 := by
    intro x
    rw [hs, (sigmoid_deriv_hasDerivAt k d x).deriv]
    change -A * ((1-2*n x) * deriv n x) + ε * (A/ε * (1-2*n x) * deriv n x) = 0
    field_simp
    ring
  have hnc : Continuous n := sigmoid_cont k d
  have hd : ContDiff ℝ 1 (deriv n) := (sigmoid_smooth k d).deriv'
  have hdd := hd.continuous_deriv (by norm_num)
  refine ⟨continuous_const.continuousOn, ?_, ?_, fun _ => n,
    (hnc.comp continuous_snd).continuousOn, (hd.continuous.comp continuous_snd).continuousOn,
    (hdd.comp continuous_snd).continuousOn, ?_, ?_⟩
  · rw [he, show deriv (fun _ : ℝ => field (base q)) = fun _ => 0 from
      funext fun x => deriv_const x _]
    exact continuous_const.continuousOn
  · intro t _
    change HasDerivAt (fun _ => field (base q)) (feedback (base q)/η) t
    rw [hf, zero_div]
    exact hasDerivAt_const _ _
  · change ContinuousOn (fun p : ℝ × ℝ =>
      F (field (base q)) * ((1-2*n p.2) * deriv n p.2) + ε * deriv (deriv n) p.2) _
    simp_rw [hv]
    exact continuous_const.continuousOn
  · intro t _
    refine ⟨(logistic_iff.mp hq).2.symm, sigmoid_smooth k d,
      sigmoid_left hk d, sigmoid_right hk d, ?_⟩
    intro x
    exact ⟨⟨(sigmoid_bounds k d x).1.le, (sigmoid_bounds k d x).2.le⟩,
      (hasDerivAt_const t (n x)).congr_deriv (hv x).symm⟩

/-- Exact correspondence (3.1), with no shape hypothesis on a steady state. -/
theorem steady_correspondence : SteadyGoal := by
  intro d ε η hε hη
  constructor
  · intro q hq
    let A := -F (field (base q))
    obtain ⟨hA, hn⟩ := equilibrium_profile hε hη hq
    have hl : Logistic ε A q :=
      logistic_iff.mpr ⟨by unfold A F; ring, hn⟩
    have hr : A ∈ roots d ε :=
      ⟨hA, by rw [← hl.1, (equilibrium_equations hη hq).1, logistic_sensor hε hA hl]⟩
    refine ⟨A, ⟨hr, hl⟩, ?_⟩
    intro B hB
    linarith [hB.2.1, hl.1]
  · intro A hr
    obtain ⟨q, hn, hf⟩ := sigmoid_state (div_pos hr.1 hε) d (-A/7)
    have hl : Logistic ε A q := logistic_iff.mpr ⟨hf, hn⟩
    refine ⟨q, ⟨logistic_equilibrium hε hr hl, hl⟩, ?_⟩
    intro z hz
    exact base_injective (data_ext (hz.2.2.trans hl.2.symm) (hz.2.1.trans hf.symm))

theorem equilibria_encard (hε : 0 < ε) (hη : 0 < η) :
    (equilibria d ε η).encard = (roots d ε).encard := by
  let f := fun q : X d => -F (field (base q))
  have eq : ∀ (q : X d) (A : ℝ), Logistic ε A q → f q = A := by
    intro q A h
    unfold f F
    rw [h.1]
    ring
  obtain ⟨h₁, h₂⟩ := steady_correspondence d ε η hε hη
  have hf : ∀ q ∈ equilibria d ε η, f q ∈ roots d ε ∧ Logistic ε (f q) q := by
    intro q hq
    obtain ⟨A, ⟨ha,h⟩, _⟩ := h₁ q hq
    rw [eq q A h]
    exact ⟨ha,h⟩
  refine encard_congr (BijOn.equiv f ⟨fun q hq => (hf q hq).1, ?_, ?_⟩)
  · intro q hq z hz he
    exact (h₂ _ (hf q hq).1).unique ⟨hq,(hf q hq).2⟩ ⟨hz, he.symm ▸ (hf z hz).2⟩
  · intro A ha
    obtain ⟨q, ⟨hq,h⟩, _⟩ := h₂ A ha
    exact ⟨q, hq, eq q A h⟩

/-- The entire equilibrium row in Theorem 1.2. The relaxation time can be
any positive real, independently of the upper bound for viscosity. -/
theorem equilibrium_counts (d : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε ∈ Ioo (0 : ℝ) a, ∀ η : ℝ, 0 < η →
      (floorS d < sLow → (equilibria d ε η).encard = 1) ∧
      (sLow ≤ floorS d → floorS d < sZero → (equilibria d ε η).encard = 3) ∧
      (sZero ≤ floorS d → (equilibria d ε η).encard = 1) := by
  obtain ⟨a, ha, h⟩ := Scalar.roots_count d
  refine ⟨a, ha, ?_⟩
  intro ε he η hη
  rw [equilibria_encard he.1 hη]
  exact h ε he

end PeriodicFronts

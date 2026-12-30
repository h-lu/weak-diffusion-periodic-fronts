module
public import ProofInterfaces.Passages
public import Checks.Conventions
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting equilibrium fields, §3.1

Use x = A/7. Multiplication by x removes the pole in (3.1).
For x > 0 the resulting function has at most one inflection point.
Rolle's theorem then bounds the number of distinct roots, including at
the lower fold, without estimating the distance between the two close roots.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Scalar
open Set Real Plan
set_option autoImplicit false

/-- The scalar equation after removal of the pole. -/
def balance (S c k x : ℝ) : ℝ :=
  x * (R (-x) - S) - c * log (1 + exp (-k * x))

private def slope (S c k x : ℝ) : ℝ :=
  (sZero - S - 723 / 125 * x - 27 / 5 * x ^ 2 + 40 * x ^ 3) +
    c * k * (exp (-k * x) / (1 + exp (-k * x)))

private def curvature (c k x : ℝ) : ℝ :=
  (-723 / 125 - 54 / 5 * x + 120 * x ^ 2) -
    c * k ^ 2 * (exp (-k * x) / (1 + exp (-k * x)) ^ 2)

theorem R_neg (x : ℝ) :
    R (-x) = sZero - 723 / 250 * x - 9 / 5 * x ^ 2 + 10 * x ^ 3 := by
  unfold sZero R
  ring

private theorem dBalance (S c k x : ℝ) :
    HasDerivAt (balance S c k) (slope S c k x) x := by
  have dx := hasDerivAt_id' x
  have g := dx.fun_neg.add_const (3 / 50)
  have r := (((g.const_mul 3).const_add (29 / 10)).fun_sub
    ((g.fun_pow 3).const_mul 10)).sub_const S
  have h := ((dx.const_mul (-k)).exp.const_add 1).log (by positivity)
  apply ((dx.fun_mul r).fun_sub (h.const_mul c)).congr_deriv
  unfold slope sZero R
  ring

private theorem dSlope (S c k x : ℝ) :
    HasDerivAt (slope S c k) (curvature c k x) x := by
  have dx := hasDerivAt_id' x
  have p := (((dx.const_mul (723 / 125)).const_sub (sZero - S)).fun_sub
    ((dx.fun_pow 2).const_mul (27 / 5))).fun_add ((dx.fun_pow 3).const_mul 40)
  have h := (dx.const_mul (-k)).exp
  apply (p.fun_add ((h.fun_div (h.const_add 1) (by positivity)).const_mul (c*k))).congr_deriv
  unfold curvature
  field_simp
  ring

theorem continuous_balance (S c k : ℝ) : Continuous (balance S c k) :=
  continuous_iff_continuousAt.mpr fun x => (dBalance S c k x).continuousAt

private theorem curvature_zero_large {x c k : ℝ} (hc : 0 < c)
    (hx : 0 < x) (h : curvature c k x = 0) : 1 / 10 < x := by
  by_contra! hle
  have hp : 0 ≤ c * k ^ 2 * (exp (-k * x) / (1 + exp (-k * x)) ^ 2) := by positivity
  unfold curvature at h
  nlinarith [mul_le_mul_of_nonneg_left hle hx.le]

private theorem curvature_increasing {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    StrictMonoOn (curvature c k) (Ioi (1 / 10)) := by
  intro a ha b _ hab
  change 1 / 10 < a at ha
  have hpoly : -723 / 125 - 54 / 5 * a + 120 * a ^ 2 <
      -723 / 125 - 54 / 5 * b + 120 * b ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a-1/5 by linarith)]
  have he : exp (-k * b) ≤ exp (-k * a) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab.le (by linarith))
  have he' : exp (-k * a) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hf : exp (-k * b) / (1 + exp (-k * b)) ^ 2 ≤
      exp (-k * a) / (1 + exp (-k * a)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := (mul_le_of_le_one_right (exp_pos (-k * b)).le he').trans (he.trans he')
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hmul)]
  unfold curvature
  linarith only [hpoly, mul_le_mul_of_nonneg_left hf (show 0 ≤ c * k ^ 2 by positivity)]

/-- There cannot be four different positive roots of the equilibrium law. -/
theorem no_four {S c k a b u v : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (ha : 0 < a) (hab : a < b) (hbu : b < u) (huv : u < v)
    (ea : balance S c k a = 0) (eb : balance S c k b = 0)
    (eu : balance S c k u = 0) (ev : balance S c k v = 0) : False := by
  have hf := (continuous_balance S c k).continuousOn (s := univ)
  have h₁ : ∀ x y, x < y → balance S c k x = 0 → balance S c k y = 0 →
      ∃ z ∈ Ioo x y, slope S c k z = 0 :=
    fun _ _ h ex ey => exists_hasDerivAt_eq_zero h (hf.mono (subset_univ _))
      (ex.trans ey.symm) (fun z _ => dBalance S c k z)
  have h₂ : ∀ x y, x < y → slope S c k x = 0 → slope S c k y = 0 →
      ∃ z ∈ Ioo x y, curvature c k z = 0 :=
    fun _ _ h ex ey => exists_hasDerivAt_eq_zero h
      ((continuous_iff_continuousAt.mpr fun z => (dSlope S c k z).continuousAt).continuousOn)
      (ex.trans ey.symm) (fun z _ => dSlope S c k z)
  obtain ⟨p, ⟨hp, hp'⟩, ep⟩ := h₁ _ _ hab ea eb
  obtain ⟨q, ⟨hq, hq'⟩, eq⟩ := h₁ _ _ hbu eb eu
  obtain ⟨r, ⟨hr, _⟩, er⟩ := h₁ _ _ huv eu ev
  obtain ⟨l, ⟨hl, hl'⟩, el⟩ := h₂ _ _ (hp'.trans hq) ep eq
  obtain ⟨m, ⟨hm, _⟩, em⟩ := h₂ _ _ (hq'.trans hr) eq er
  have hl0 := curvature_zero_large hc (ha.trans (hp.trans hl)) el
  exact (curvature_increasing hc hk hl0 (hl0.trans (hl'.trans hm)) (hl'.trans hm)).ne
    (el.trans em.symm)



/-- Multiplying the equation by a positive x is reversible. -/
theorem mem_iff {d ε x : ℝ} :
    7 * x ∈ roots d ε ↔ 0 < x ∧ balance (floorS d) (4*ε/7) (7*|d|/ε) x = 0 := by
  simp only [roots, mem_ofPred_eq, balance, show -(7*x)/7 = -x by ring,
    show -(7*x)*|d|/ε = -(7*|d|/ε)*x by ring]
  constructor
  · rintro ⟨hp, he⟩
    have hx : 0 < x := by linarith
    refine ⟨hx, ?_⟩
    rw [he]
    field_simp
    ring
  · rintro ⟨hx, he⟩
    refine ⟨by linarith, ?_⟩
    generalize log _ = L at he ⊢
    field_simp
    linarith only [he]

private theorem all_roots {d ε : ℝ} (he : 0 < ε) {x y z : ℝ}
    (hx : 7*x ∈ roots d ε) (hy : 7*y ∈ roots d ε) (hz : 7*z ∈ roots d ε)
    (hxy : x < y) (hyz : y < z) :
    roots d ε = {7*x, 7*y, 7*z} := by
  refine Subset.antisymm ?_ (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
  intro A hA
  obtain ⟨w, rfl⟩ : ∃ w : ℝ, A = 7*w := ⟨A/7, by ring⟩
  rw [mem_iff] at hx hy hz hA
  simp only [mem_insert_iff, mem_singleton_iff]
  have hc : 0 < 4*ε/7 := by positivity
  have hk : 0 ≤ 7*|d|/ε := by positivity
  rcases lt_trichotomy w x with hw | rfl | hw
  · exact (no_four hc hk hA.1 hw hxy hyz hA.2 hx.2 hy.2 hz.2).elim
  · exact Or.inl rfl
  rcases lt_trichotomy w y with hw' | rfl | hw'
  · exact (no_four hc hk hx.1 hw hw' hyz hx.2 hA.2 hy.2 hz.2).elim
  · exact Or.inr (Or.inl rfl)
  rcases lt_trichotomy w z with hw'' | rfl | hw''
  · exact (no_four hc hk hx.1 hxy hw' hw'' hx.2 hy.2 hA.2 hz.2).elim
  · exact Or.inr (Or.inr rfl)
  · exact (no_four hc hk hx.1 hxy hyz hw'' hx.2 hy.2 hz.2 hA.2).elim

private theorem lower_fold : 1/10 < -eL ∧ -eL < 1/2 := by
  have h₁ : 3 < √10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : √10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold eL
  constructor <;> field_simp <;> linarith

theorem fold_min {x : ℝ} (hx : 0 ≤ x) : sLow ≤ R (-x) := by
  let a := 1 / √10
  have ha : a ^ 2 = 1 / 10 := by
    unfold a
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hat : 1/10 < 3/50 + a := by
    unfold a
    linarith [show 1/10 < -(-(3/50) - 1/√10) from lower_fold.1]
  have he : R (-x) - sLow = 10 * (x - (3/50 + a)) ^ 2 * (x + 2*a - 3/50) := by
    change R (-x) - R (-(3/50) - a) = _
    unfold R
    linear_combination (30*x - 30*(3/50+a)) * ha
  rw [← sub_nonneg, he]
  exact mul_nonneg (by positivity) (by linarith)

private theorem log_bound {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    log (1 + exp (-k * x)) ≤ 1 := by
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hx)
  linarith only [he, log_le_sub_one_of_pos (by positivity : 0 < 1 + exp (-k*x))]

private theorem balance_zero_neg {S c k : ℝ} (hc : 0 < c) : balance S c k 0 < 0 := by
  simp only [balance, zero_mul, mul_zero, exp_zero, zero_sub, neg_neg_iff_pos]
  exact mul_pos hc (log_pos (by norm_num))

private theorem small_test {S : ℝ} (hS : S < sZero) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/10 ∧ S < R (-b) ∧
      ∀ c k, 0 < c → 0 ≤ k → StrictMonoOn (balance S c k) (Icc 0 b) := by
  let b := min (1/10) ((sZero-S)/10)
  have hb : 0 < b := lt_min (by norm_num) (by linarith)
  have hb' : b ≤ 1/10 := min_le_left _ _
  have hS' : b ≤ (sZero-S)/10 := min_le_right _ _
  refine ⟨b, hb, hb', ?_, ?_⟩
  · rw [R_neg]
    nlinarith [show 0 < b ^ 3 by positivity]
  intro c k hc hk
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) (continuous_balance _ _ _).continuousOn ?_
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := interior_subset hx
  rw [(dBalance S c k x).deriv, slope]
  have hb₁ := mul_le_mul_of_nonneg_left (hx₁.trans hb') hx₀
  exact add_pos_of_pos_of_nonneg (by nlinarith [show 0 ≤ x ^ 3 by positivity]) (by positivity)



private theorem test_pos {S b c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (hb : 0 < b)
    (h : c < b * (R (-b) - S)) : 0 < balance S c k b := by
  exact sub_pos.mpr ((mul_le_of_le_one_right hc.le (log_bound hk hb.le)).trans_lt h)

private theorem low {d ε b : ℝ} (he : 0 < ε) (hS : floorS d < sLow)
    (hb : 0 < b) (ht : 4*ε/7 < b*(sLow-floorS d))
    (hm : StrictMonoOn (balance (floorS d) (4*ε/7) (7*|d|/ε)) (Icc 0 b)) :
    (roots d ε).encard = 1 := by
  let c := 4*ε/7
  let k := 7*|d|/ε
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have hpos : ∀ x, b ≤ x → 0 < balance (floorS d) c k x := by
    intro x hx
    exact test_pos hc hk (hb.trans_le hx)
      (ht.trans_le (mul_le_mul hx (by linarith [fold_min (hb.trans_le hx).le]) (sub_nonneg.mpr hS.le)
        (hb.trans_le hx).le))
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo hb.le (continuous_balance _ _ _).continuousOn
    (show (0 : ℝ) ∈ Ioo (balance (floorS d) c k 0) (balance (floorS d) c k b) from
      ⟨balance_zero_neg hc, hpos b le_rfl⟩)
  refine encard_eq_one.mpr ⟨7*x, Subset.antisymm ?_
    (singleton_subset_iff.mpr (mem_iff.mpr ⟨hx.1, ex⟩))⟩
  intro A hA
  obtain ⟨w, rfl⟩ : ∃ w : ℝ, A = 7*w := ⟨A/7, by ring⟩
  rw [mem_iff] at hA
  have hwb : w < b := lt_of_not_ge fun h => (hpos w h).ne' hA.2
  exact mem_singleton_iff.mpr (congrArg (7 * ·) (hm.injOn ⟨hA.1.le, hwb.le⟩
    (Ioo_subset_Icc_self hx) (hA.2.trans ex.symm)))

private theorem large_test (S : ℝ) {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    ∃ b : ℝ, 1 < b ∧ 0 < balance S c k b := by
  obtain ⟨b, h⟩ := exists_gt (max 1 (S+c))
  obtain ⟨hb, hs⟩ := max_lt_iff.mp h
  have hp : 0 < b := by linarith
  have hsq : b < b ^ 2 := by nlinarith
  have hcube : b ^ 2 < b ^ 3 := by nlinarith [mul_lt_mul_of_pos_left hsq hp]
  have hr : b < R (-b) := by
    rw [R_neg]
    linarith [threshold_order.1, threshold_order.2.1]
  exact ⟨b, hb, test_pos hc hk hp
    (lt_trans (show c < R (-b) - S by linarith)
      (lt_mul_of_one_lt_left (by linarith) hb))⟩

private theorem middle {d ε b : ℝ} (he : 0 < ε) (hS : sLow ≤ floorS d)
    (hb : 0 < b) (hb' : b ≤ 1/10) (ht : 4*ε/7 < b * (R (-b) - floorS d)) :
    (roots d ε).encard = 3 := by
  let c := 4*ε/7
  let k := 7*|d|/ε
  let f := balance (floorS d) c k
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have h₀ : f 0 < 0 := balance_zero_neg hc
  have h₁ : 0 < f b := test_pos hc hk hb ht
  have hbl := hb'.trans_lt lower_fold.1
  have h₂ : f (-eL) < 0 := by
    unfold f balance
    rw [neg_neg]
    exact sub_neg.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (hb.trans hbl).le (sub_nonpos.mpr hS))
      (mul_pos hc (log_pos (lt_add_of_pos_right _ (exp_pos _)))))
  obtain ⟨u, hu, hu'⟩ := large_test (floorS d) hc hk
  have hlu := lower_fold.2.trans (show 1/2 < u by linarith)
  have hf : Continuous f := continuous_balance _ _ _
  obtain ⟨x, ⟨hx,hx'⟩, ex⟩ := intermediate_value_Ioo hb.le hf.continuousOn ⟨h₀, h₁⟩
  obtain ⟨y, ⟨hy,hy'⟩, ey⟩ := intermediate_value_Ioo' hbl.le hf.continuousOn ⟨h₂, h₁⟩
  obtain ⟨z, ⟨hz,_⟩, ez⟩ := intermediate_value_Ioo hlu.le hf.continuousOn ⟨h₂, hu'⟩
  rw [all_roots he (mem_iff.mpr ⟨hx, ex⟩) (mem_iff.mpr ⟨hb.trans hy, ey⟩)
    (mem_iff.mpr ⟨(hb.trans hbl).trans hz, ez⟩) (hx'.trans hy) (hy'.trans hz)]
  rw [encard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff, not_or]; constructor <;> linarith),
    encard_insert_of_notMem (by simp only [mem_singleton_iff]; linarith),
    encard_singleton]
  norm_num



private theorem outside {S c k x : ℝ} (hS : sZero ≤ S) (hc : 0 < c)
    (hx : 0 < x) (he : balance S c k x = 0) : 1/2 < x ∧ S < R (-x) := by
  have h : 0 < x * (R (-x) - S) :=
    (sub_eq_zero.mp he).symm ▸ (mul_pos hc (log_pos
      (lt_add_of_pos_right 1 (exp_pos (-k*x)))))
  have hs : S < R (-x) := sub_pos.mp (pos_of_mul_pos_right h hx.le)
  refine ⟨?_, hs⟩
  by_contra! hle
  rw [R_neg] at hs
  have h₁ := mul_le_mul_of_nonneg_left hle hx.le
  have h₂ := mul_le_mul_of_nonneg_left h₁ hx.le
  nlinarith

private theorem no_two_high {S c k x y : ℝ} (hS : sZero ≤ S) (hc : 0 < c) (hk : 0 ≤ k)
    (hx : 0 < x) (ex : balance S c k x = 0) (ey : balance S c k y = 0)
    (hxy : x < y) : False := by
  obtain ⟨hx', hs⟩ := outside hS hc hx ex
  have hr : R (-x) < R (-y) := by
    rw [R_neg, R_neg]
    have hp : 0 < 10*(y^2+y*x+x^2) - 9/5*(x+y) - 723/250 := by
      nlinarith [mul_pos (show 0 < x-1/2 by linarith) (show 0 < y-1/2 by linarith)]
    linarith only [mul_pos (sub_pos.mpr hxy) hp]
  have hm : x * (R (-x) - S) < y * (R (-y) - S) := by
    exact (mul_lt_mul_of_pos_right hxy (sub_pos.mpr hs)).trans
      (mul_lt_mul_of_pos_left (by linarith) (hx.trans hxy))
  have hl : log (1 + exp (-k*y)) ≤ log (1 + exp (-k*x)) :=
    log_le_log (by positivity) (by
      have ht := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy.le (neg_nonpos.mpr hk))
      linarith)
  unfold balance at ex ey
  linarith only [ex, ey, hm, mul_le_mul_of_nonneg_left hl hc.le]

private theorem high {d ε : ℝ} (he : 0 < ε) (hS : sZero ≤ floorS d) :
    (roots d ε).encard = 1 := by
  let c := 4*ε/7
  let k := 7*|d|/ε
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨u, hu, hu'⟩ := large_test (floorS d) hc hk
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo (show 0 ≤ u by linarith)
    (continuous_balance (floorS d) c k).continuousOn ⟨balance_zero_neg hc, hu'⟩
  refine encard_eq_one.mpr ⟨7*x, Subset.antisymm ?_
    (singleton_subset_iff.mpr (mem_iff.mpr ⟨hx.1, ex⟩))⟩
  intro A hA
  obtain ⟨w, rfl⟩ : ∃ w : ℝ, A = 7*w := ⟨A/7, by ring⟩
  rw [mem_iff] at hA
  rcases lt_trichotomy w x with h | rfl | h
  · exact (no_two_high hS hc hk hA.1 hA.2 ex h).elim
  · exact mem_singleton _
  · exact (no_two_high hS hc hk hx.1 ex hA.2 h).elim

/-- All three root counts. At the lower fold the value of the balance at
the fold is strictly negative for every positive viscosity. -/
theorem roots_count : RootsGoal := by
  intro d
  rcases lt_or_ge (floorS d) sZero with hS | hS
  · obtain ⟨b, hb, hb', hr, hm⟩ := small_test hS
    rcases lt_or_ge (floorS d) sLow with h | h
    · refine ⟨b*(sLow-floorS d), mul_pos hb (sub_pos.mpr h), ?_⟩
      rintro ε ⟨he, ht⟩
      refine ⟨fun _ => low he h hb (by linarith) (hm _ _ (by positivity) (by positivity)), ?_, ?_⟩
      · exact fun h' => (h.not_ge h').elim
      · exact fun h' => (hS.not_ge h').elim
    · refine ⟨b*(R (-b)-floorS d), mul_pos hb (sub_pos.mpr hr), ?_⟩
      rintro ε ⟨he, ht⟩
      exact ⟨fun h' => (h.not_gt h').elim, fun _ _ => middle he h hb hb' (by linarith),
        fun h' => (hS.not_ge h').elim⟩
  · refine ⟨1, one_pos, ?_⟩
    rintro ε ⟨he, _⟩
    exact ⟨fun h => ((h.trans threshold_order.2.1).not_ge hS).elim,
      fun _ h' => (h'.not_ge hS).elim, fun _ => high he hS⟩

end PeriodicFronts.Scalar

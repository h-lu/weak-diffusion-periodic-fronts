module
public import Solutions.RegularFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing two short restarts

At a fixed positive lag the free heat term maps the L² difference to
a full jet with a uniform bound. The remaining terms cost the square
root of the lag times a uniform strip bound.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t s r h a b K M C B : ℝ} {n : ℕ} {f : ℝ → ℝ}

def smoothCost (ε r : ℝ) :=
  max (heatCost ε / √r) ((heatCost ε / √(r/2))^2)

theorem smooth_free (hε : 0 < ε) (hr : 0 < r) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ B) (hf : Bound₂ f C) (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    Bound₂ (diffN h n (sweep (kernel ε r) f)) (smoothCost ε r * C * h^n) := by
  have h₁ := hf.heatX hc.measurable hε hr
  have hi := slideDerivative_of_deriv (heat_deriv hε hr hc hb)
    (sweep_bdd_cont (heatX_int hε hr) hc hb) h₁.1
  rcases hn with rfl | rfl
  · rw [pow_one]
    exact (hi.inc_bound hh).weaken (mul_le_mul_of_nonneg_right
      (h₁.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.nn)) hh.le)
  have hr' := half_pos hr
  have hc' := sweep_bdd_cont (heatX_int hε hr') hc hb
  have h₂ := (hf.heatX hc.measurable hε hr').heatX hc'.measurable hε hr'
  rw [← mul_assoc, ← sq] at h₂
  have hj := slideDerivative_of_deriv (heatX_deriv hε hr hc hb)
    (sweep_bdd_cont (heatX_int hε hr') hc' (heatX_bdd hε hr' hc hb)) h₂.1
  exact (hi.double_bound hj hh).weaken (mul_le_mul_of_nonneg_right
    (h₂.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf.nn)) (sq_nonneg h))

theorem smooth_between (hε : 0 < ε) (hη : 0 < η) (q p : D d) (ht : 0 < t) (hs : 0 < s)
    (hr : 0 < r) (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    Bound₂ (diffN h n (fun x =>
      sweep (kernel ε r) (density (evolveD hε hη q t)) x -
      sweep (kernel ε r) (density (evolveD hε hη p s)) x))
      (smoothCost ε r * √(dist (evolveD hε hη q t) (evolveD hε hη p s)) * h^n) := by
  have hf := (evolveN_strips hε hη q).space ht
  have hg := (evolveN_strips hε hη p).space hs
  have hb := evolveN_abs hε hη q ht
  have hc := evolveN_abs hε hη p hs
  have hq := evolveN_ae hε hη q ht
  have hp := evolveN_ae hε hη p hs
  rw [← sweep_congr (EventuallyEq.refl _ _) hq, ← sweep_congr (EventuallyEq.refl _ _) hp,
    ← sweep_sub (heat_int hε hr) hf hg hb hc]
  exact smooth_free hε hr (hf.sub hg) (fun x => (abs_sub _ _).trans
    (add_le_add (hb x) (hc x))) ((density_difference₂ _ _).congr
      (hq.symm.sub hp.symm)) hh hn

structure StripBounds (hε : 0 < ε) (hη : 0 < η) (q : D d) (a b M K : ℝ) : Prop where
  amp : ∀ t ∈ Icc a b, |amplitude hε hη q t| ≤ M
  gaps : ∀ t ∈ Icc a b, ∀ h : ℝ, 0 < h → ∀ n : ℕ, n = 1 ∨ n = 2 →
    diffSize h n (evolveD hε hη q t) ≤ K*h^n

theorem stripBounds_ball (hε : 0 < ε) (hη : 0 < η) (ha : 0 < a) (hb : 0 < b)
    (hB : 0 ≤ B) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ q : D d, ‖q.val‖ ≤ B → StripBounds hε hη q a b M K := by
  obtain ⟨L,hL,hl⟩ := flowBound_ball (d := d) hε hη hb.le hB
  obtain ⟨K,hK,hk⟩ := strip_differences (d := d) hε hη ha b hL.le
  exact ⟨7*L,K,by positivity,hK,fun q hq =>
    ⟨fun _ ht => (hl q hq).amplitude ⟨ha.le.trans ht.1,ht.2⟩,hk q (hl q hq)⟩⟩

theorem StripBounds.remainder {hε : 0 < ε} {hη : 0 < η} {q : D d}
    (hq : StripBounds hε hη q a b M K) (ha : 0 < a)
    (ht : t ∈ Icc (a+r) b) (hr : 0 < r) (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    Bound₂ (diffN h n (fun x => density (evolveD hε hη q t) x -
      sweep (kernel ε r) (density (evolveD hε hη q (t-r))) x))
      (nonlinearCost ε M r * K * h^n) := by
  have hp : 0 < t-r := by linarith [ht.1]
  have hi : ∀ z ∈ Ioo 0 r, t-r+z ∈ Icc a b :=
    fun z hz => ⟨by linarith [ht.1,hz.1], by linarith [ht.2,hz.2]⟩
  have he := diffN_update hε hη (evolveD hε hη q (t-r)) hr hh hn
    (M := M) (K := K*h^n) (by
      intro z hz
      unfold amplitude
      rw [← evolveD_add hε hη q hp.le hz.1.le]
      exact hq.amp _ (hi z hz)) (by
        intro z hz
        rw [← evolveD_add hε hη q hp.le hz.1.le]
        exact hq.gaps _ (hi z hz) h hh n hn)
  rw [← evolveD_add hε hη q hp.le hr.le, sub_add_cancel, ← mul_assoc] at he
  exact he

theorem regular_restart_estimate (hε : 0 < ε) (hη : 0 < η) {q p : D d}
    (hq : StripBounds hε hη q a b M K) (hp : StripBounds hε hη p a b M K) (ha : 0 < a)
    (ht : t ∈ Icc (a+r) b) (hs : s ∈ Icc (a+r) b) (hr : 0 < r) :
    dist (evolveX hε hη q t) (evolveX hε hη p s) ≤
      dist (evolveD hε hη q t) (evolveD hε hη p s)
      + √(dist (evolveD hε hη q t) (evolveD hε hη p s))
      + 2 * (smoothCost ε r * √(dist (evolveD hε hη q (t-r)) (evolveD hε hη p (s-r)))
        + 2 * (nonlinearCost ε M r * K)) := by
  have ht' := (add_pos ha hr).trans_le ht.1
  have hs' := (add_pos ha hr).trans_le hs.1
  have he₁ := evolveX_base hε hη q ht'
  have he₂ := evolveX_base hε hη p hs'
  rw [← he₁,← he₂]
  apply regular_dist_estimate
  intro n hn h hh
  have h₁ := hq.remainder ha ht hr hh hn
  have h₂ := hp.remainder ha hs hr hh hn
  have h₃ := smooth_between hε hη q p
    (show 0 < t-r by linarith [ht.1]) (show 0 < s-r by linarith [hs.1]) hr hh hn
  unfold deltaN
  rw [diffN_sub, he₁, he₂, add_mul, mul_assoc 2, two_mul (nonlinearCost _ _ _ * _ * _)]
  rw [diffN_sub] at h₁ h₂ h₃
  exact (h₃.add (h₁.sub h₂)).congr (Eventually.of_forall fun _ => by dsimp only; ring)

end PeriodicFronts

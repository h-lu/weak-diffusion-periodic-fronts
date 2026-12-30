module
public import Solutions.InteriorL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering a square-integrable jet from spatial differences

By the mean value theorem the second quotient at a fixed point is the
classical second derivative at a point at distance at most twice the
spacing. Fatou thus applies without bounds on higher derivatives.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t h C : ℝ} {n : ℕ} {f g : ℝ → ℝ}

theorem double_slope (hf : ContDiff ℝ 2 f) (x : ℝ) (hh : 0 < h) :
    ∃ z ∈ Ioo x (x+2*h), deriv (deriv f) z = (h^2)⁻¹ * diffN h 2 f x := by
  have hd := hf.differentiable (by norm_num)
  have hd' : ∀ y, HasDerivAt (inc h f) (inc h (deriv f) y) y := fun y =>
    ((hd (y+h)).hasDerivAt.comp_add_const y h).fun_sub (hd y).hasDerivAt
  have hc : Continuous (inc h f) := continuous_iff_continuousAt.mpr fun y =>
    (hd' y).continuousAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right x hh)
    hc.continuousOn (fun z _ => hd' z)
  have hd₂ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope _ (lt_add_of_pos_right y hh)
    hd₂.continuous.continuousOn (hd₂.differentiable (by norm_num)).differentiableOn
  refine ⟨z,⟨hy.1.trans hz.1,by linarith [hy.2,hz.2]⟩,?_⟩
  rw [hz', add_sub_cancel_left]
  change inc h (deriv f) y / h = _
  rw [he, add_sub_cancel_left, diffN_two]
  simp only [inc]
  field_simp

theorem double_slope_limit (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Tendsto (fun h => (h^2)⁻¹ * diffN h 2 f x) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (deriv f) x)) := by
  have hd₂ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hc := (hd₂.continuous_deriv (by norm_num)).continuousAt (x := x)
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc r hr
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with k hk
  obtain ⟨z,hz,he⟩ := double_slope hf x hk.1
  rw [← he]
  apply h
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
  linarith [hz.2,hk.2]

def DerivLimit (n : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ x, Tendsto (fun h => (h^n)⁻¹ * diffN h n f x) (𝓝[>] (0 : ℝ)) (𝓝 (g x))

theorem derivLimit_one (hf : Differentiable ℝ f) : DerivLimit 1 f (deriv f) := by
  intro x
  simpa only [pow_one, smul_eq_mul, diffN_one, inc] using
    (hf x).hasDerivAt.tendsto_slope_zero_right

theorem bound₂_derivLimit (hg : Continuous g) (hl : DerivLimit n f g)
    (hb : ∀ h : ℝ, 0 < h → Bound₂ (diffN h n f) (C*h^n)) :
    Bound₂ g C := by
  let a := fun i : ℕ => (1 : ℝ)/(i+1)
  have ha : ∀ i, 0 < a i := fun _ => by unfold a; positivity
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall ha)
  refine Bound₂.limit (F := fun i x => (a i^n)⁻¹ * diffN (a i) n f x)
    (fun i => ?_) hg.aestronglyMeasurable (Eventually.of_forall fun x => (hl x).comp ht)
  have h := ha i
  refine ((hb _ h).scale _).weaken ?_
  rw [abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

theorem evolveN_deriv₂ (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    MemLp (deriv (evolveN hε hη q t)) 2 volume ∧
    MemLp (deriv (deriv (evolveN hε hη q t))) 2 volume := by
  obtain ⟨M,hM,hm⟩ := flowBound_ball (d := d) hε hη ht.le (norm_nonneg q.val)
  obtain ⟨K,_,hk⟩ := strip_differences (d := d) hε hη ht t hM.le
  have hd := evolveN_regular hε hη q
  have hc := hd.contDiff ht
  have hb : ∀ n : ℕ, n = 1 ∨ n = 2 → ∀ h : ℝ, 0 < h →
      Bound₂ (diffN h n (evolveN hε hη q t)) (K*h^n) := by
    intro n hn h hh
    exact ((diffSize_bound hh hn _).weaken
      (hk q (hm q le_rfl) t ⟨le_rfl,le_rfl⟩ h hh n hn)).congr
      (diffN_congr (evolveN_ae hε hη q ht).symm h n)
  exact ⟨(bound₂_derivLimit (hd.one.space ht)
    (derivLimit_one (hc.differentiable (by norm_num))) (hb _ (.inl rfl))).1,
    (bound₂_derivLimit (hd.two.space ht) (double_slope_limit hc) (hb _ (.inr rfl))).1⟩

theorem evolveD_regular (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    ∃ x : X d, base x = evolveD hε hη q t := by
  obtain ⟨h₁,h₂⟩ := evolveN_deriv₂ hε hη q ht
  exact lift_smooth (evolveN_ae hε hη q ht).symm
    ((evolveN_regular hε hη q).contDiff ht) h₁ h₂

end PeriodicFronts

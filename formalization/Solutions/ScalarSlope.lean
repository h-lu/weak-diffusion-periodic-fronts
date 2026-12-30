module
public import Solutions.ProfileFlux
public import Solutions.LinearComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform spatial slope up to a rough initial trace

The bound is uniform in the density and its excess mass. The time where
the equation is restarted is a fixed fraction of the evaluation time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε d t T L M C : ℝ} {u v : ST} {Y : ℝ → D d} {E : ℝ → ℝ}

theorem OnStrips.sub (hu : OnStrips u) (hv : OnStrips v) :
    OnStrips (fun t x => u t x - v t x) := by
  refine ⟨hu.cont.sub hv.cont,fun a b ha => ?_⟩
  obtain ⟨M,hM,hm⟩ := hu.bounded a b ha
  obtain ⟨N,hN,hn⟩ := hv.bounded a b ha
  exact ⟨M+N,add_nonneg hM hN,fun t ht x =>
    (abs_sub _ _).trans (add_le_add (hm t ht x) (hn t ht x))⟩

theorem OnStrips.neg (hu : OnStrips u) : OnStrips (fun t x => -u t x) := by
  refine ⟨hu.cont.neg,fun a b ha => ?_⟩
  obtain ⟨M,hM,hm⟩ := hu.bounded a b ha
  exact ⟨M,hM,fun t ht x => by rw [abs_neg]; exact hm t ht x⟩

theorem flux_gap {r a b : ℝ} (hr : |r| ≤ L)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |r * (a*(1-a)) - r * (b*(1-b))| ≤ L * |a-b| := by
  rw [← mul_sub, abs_mul, ← mobility_eq ha, ← mobility_eq hb]
  exact mul_le_mul hr (mobility_lip _ _) (abs_nonneg _) ((abs_nonneg _).trans hr)

theorem short_slope (hε : 0 < ε) (hT : 0 < T) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ → ℝ) (u : ST), ContinuousOn A (Ioi 0) →
      (∀ r ∈ Ioc 0 T, |A r| ≤ L) → SpatialRegular u →
      (∀ r, 0 < r → ∀ x, u r x ∈ Icc (0:ℝ) 1) → Restarts ε u (flux A u) →
      ∀ t ∈ Ioc 0 T, ∀ x, |spatialD u t x| ≤ C / √t := by
  have h₀ := heatCost_pos hε
  obtain ⟨δ,hδ,hδ',hc⟩ := short_sqrt (4*heatCost ε*L) (half_pos hT)
  let c := δ/T
  have hp : 0 < c := div_pos hδ hT
  have hl : c*T = δ := div_mul_cancel₀ _ hT.ne'
  have hg : c < 1 := (div_lt_one hT).mpr (hδ'.trans_lt (half_lt_self hT))
  refine ⟨4*heatCost ε / √c + 2*√T, by positivity,?_⟩
  intro A u hA hB hu hb he t ht x
  have ht' := ht.1
  let s := t-c*t
  have hs : 0 < s := sub_pos.mpr (mul_lt_of_lt_one_left ht' hg)
  have heq : s+c*t = t := sub_add_cancel _ _
  have hsub : Icc s (s+c*t) ⊆ Ioc 0 T := by
    rw [heq]
    exact fun _ h => ⟨hs.trans_le h.1,h.2.trans ht.2⟩
  have hc' : 4*heatCost ε*L * √(c*t) ≤ 1/2 := by
    refine le_trans ?_ hc
    gcongr
    exact (mul_le_mul_of_nonneg_left ht.2 hp.le).trans hl.le
  have hm : UniformBound u s (s+c*t) 1 := fun r hr z =>
    (abs_of_nonneg (hb r (hs.trans_le hr.1) z).1).le.trans (hb r (hs.trans_le hr.1) z).2
  have hv : ∀ r ∈ Icc s (s+c*t), ∀ x y,
      |flux A u r y - flux A u r x| ≤ L * (|u r y - u r x| + |y-x|) :=
    fun r hr x y => (flux_gap (hB _ (hsub hr)) (hb _ (hsub hr).1 y)
      (hb _ (hsub hr).1 x)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (abs_nonneg _)) hL)
  have hi := interior_increments hε hu.zero (flux_strips hA hu.zero) he hs
    (mul_pos hp ht') zero_le_one hm hL hv hc'
  rw [heq] at hi
  refine (derivative_bound (by positivity) hi (hu.dx _ ht' x)).trans ?_
  calc
    _ = (4*heatCost ε/√c + 2*√t)/√t := by
      rw [sqrt_mul hp.le]
      field_simp
      ring_nf
      simp only [sq_sqrt hp.le, sq_sqrt ht'.le]
      ring
    _ ≤ _ := by gcongr; exact ht.2

theorem Plan.Prescribed.slope (h : Prescribed ε E Y) (hε : 0 < ε) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x, |spatialD (scalarN ε Y) t x| ≤ C / √t := by
  have hc : ContinuousOn (coeff Y) (Ici 0) :=
    continuousOn_const.mul ((continuous_field d).comp_continuousOn h.1)
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono
    (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))
  obtain ⟨C,hC,hh⟩ := short_slope hε hT
    ((norm_nonneg _).trans (hL 0 (left_mem_Icc.mpr hT.le)))
  exact ⟨C,hC,hh (coeff Y) _ h.coeff_cont (fun _ hr => by
    rw [← Real.norm_eq_abs]; exact hL _ (Ioc_subset_Icc_self hr)) (h.regular hε)
    (fun _ hr => h.bounds hε hr) (h.restarts hε)⟩

end PeriodicFronts

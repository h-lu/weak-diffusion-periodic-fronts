module
public import Solutions.Strips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Spatial Lipschitz regularization without differentiating a rough input

At elapsed time r restart halfway back. The initial contribution costs
r⁻¹ᐟ². A factor of the elapsed time controls the supremum of translated
increments, allowing absorption of the singular integral on short intervals.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε a b s t τ x h M L : ℝ} {u v : ST}

theorem sup_absorb {α : Type*} {f : α → ℝ} {S : Set α} {B C : ℝ}
    (hf : ∀ i ∈ S, f i ≤ B)
    (hu : ∀ K : ℝ, 0 ≤ K → (∀ i ∈ S, f i ≤ K) → ∀ i ∈ S, f i ≤ C + K/2)
    (hC : 0 ≤ C) : ∀ i ∈ S, f i ≤ 2*C := by
  let V := insert 0 (f '' S)
  have hv : BddAbove V := by
    refine ⟨max 0 B, ?_⟩
    rintro y (rfl|⟨x,hx,rfl⟩)
    · exact le_max_left _ _
    exact (hf x hx).trans (le_max_right _ _)
  have hk : 0 ≤ sSup V := le_csSup hv (mem_insert _ _)
  have hd : ∀ i ∈ S, f i ≤ sSup V := fun i hi =>
    le_csSup hv (mem_insert_of_mem _ (mem_image_of_mem _ hi))
  have he : sSup V ≤ C + sSup V / 2 := by
    refine csSup_le ⟨0,mem_insert _ _⟩ ?_
    rintro y (rfl|⟨x,hx,rfl⟩)
    · positivity
    exact hu (sSup V) hk hd x hx
  exact fun i hi => (hd i hi).trans (by linarith)

theorem short_sqrt (C : ℝ) (ha : 0 < a) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ a ∧ C * √τ ≤ 1/2 := by
  have hc : Continuous (fun t => C * √t) := continuous_const.mul continuous_sqrt
  have he := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨τ,hτ,h⟩ := (Eventually.and (Ioo_mem_nhdsGT ha :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 a)
    (he.eventually_lt_const (show C*√(0 : ℝ) < 1/2 by norm_num))).exists
  exact ⟨τ,hτ.1,hτ.2.le,h.le⟩

theorem half_step_estimate {r H K A : ℝ} (hr : 0 < r) (ht : r ≤ τ) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hc : 4*A*L * √τ ≤ 1/2) :
    r * ((A / √(r/2) * M * H + A * (2*√(r/2)) * (L * (K / (r/2)))) + H) ≤
      (2*A*M * √τ + τ)*H + K / 2 := by
  have h₁ : r * (A / √(r/2)) = 2*A * √(r/2) := by
    field_simp
    ring_nf
    rw [sq_sqrt (by positivity)]
    ring
  have h₂ : r * (A * (2*√(r/2)) * (L * (K / (r/2)))) = 4*A*L*√(r/2)*K := by
    field_simp
    ring
  have hj : √(r/2) ≤ √τ := sqrt_le_sqrt ((half_le_self hr.le).trans ht)
  calc
    _ = (2*A*M * √(r/2) + r)*H + 4*A*L*√(r/2)*K := by
      rw [mul_add, mul_add r, ← mul_assoc r _ H, ← mul_assoc r _ M, h₁, h₂]
      ring
    _ ≤ _ := by
      apply add_le_add
      · gcongr
      have hh := (mul_le_mul_of_nonneg_left hj
        (by positivity : 0 ≤ 4*A*L)).trans hc
      linarith [mul_le_mul_of_nonneg_right hh hK]


theorem interior_increments (hε : 0 < ε) (hu : OnStrips u) (hv : OnStrips v)
    (he : Restarts ε u v) (hs : 0 < s) (hτ : 0 < τ)
    (hM : 0 ≤ M) (hm : UniformBound u s (s+τ) M) (hL : 0 ≤ L)
    (hl : ∀ t ∈ Icc s (s+τ), ∀ x y : ℝ, |v t y - v t x| ≤ L * (|u t y - u t x| + |y-x|))
    (hc : 4*heatCost ε*L * √τ ≤ 1/2) (x y : ℝ) :
    |u (s+τ) y - u (s+τ) x| ≤ (2*(2*heatCost ε*M * √τ + τ) / τ) * |y-x| := by
  let F := fun p : ℝ × ℝ =>
    p.1 * (|u (s+p.1) (y-p.2) - u (s+p.1) (x-p.2)| + |y-x|)
  let S := Ioc 0 τ ×ˢ (univ : Set ℝ)
  have h₀ := heatCost_pos hε
  have h₁ : ∀ p ∈ S, F p ≤ τ * (M+M+|y-x|) := by
    rintro ⟨r,z⟩ hp
    have hr : r ∈ Ioc 0 τ := hp.1
    have ht : s+r ∈ Icc s (s+τ) := ⟨le_add_of_nonneg_right hr.1.le,add_le_add_right hr.2 _⟩
    exact mul_le_mul hr.2 (add_le_add ((abs_sub _ _).trans
      (add_le_add (hm _ ht _) (hm _ ht _))) le_rfl) (by positivity) hτ.le
  have h₂ : ∀ K : ℝ, 0 ≤ K → (∀ p ∈ S, F p ≤ K) → ∀ p ∈ S,
      F p ≤ (2*heatCost ε*M * √τ + τ)*|y-x| + K/2 := by
    rintro K hK hk ⟨r,z⟩ hp
    have hr : r ∈ Ioc 0 τ := hp.1
    have h := half_pos hr.1
    have hr' := (half_le_self hr.1.le).trans hr.2
    have ht : s+r/2 ∈ Icc s (s+τ) := ⟨le_add_of_nonneg_right h.le,add_le_add_right hr' _⟩
    have hd : ∀ a ∈ Ioo 0 (r/2), ∀ w, |v (s+r/2+a) (y-z-w) - v (s+r/2+a) (x-z-w)| ≤
        L * (K / (r/2)) := by
      intro a ha w
      have h₃ : r/2+a ∈ Ioc 0 τ := ⟨add_pos h ha.1, by linarith [ha.2,hr.2]⟩
      have h₄ : s+r/2+a ∈ Icc s (s+τ) := ⟨by linarith [ha.1],by linarith [ha.2,hr.2]⟩
      have hv' := hk (r/2+a,z+w) ⟨h₃,mem_univ _⟩
      dsimp only [F] at hv'
      rw [← sub_sub, ← sub_sub, ← add_assoc] at hv'
      refine (hl _ h₄ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right, le_div_iff₀' h]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha.1.le)
        (by positivity)).trans hv'
    have hb := response_increment hε hv (add_pos hs h) h (x-z) (y-z) hd
    have hg := heat_spatial_lip hε h (hu.space (add_pos hs h)) (hm _ ht) (x-z) (y-z)
    rw [sub_sub_sub_cancel_right] at hg
    have he' : ∀ x, u (s+r) x = sweep (kernel ε (r/2)) (u (s+r/2)) x +
        response ε v (s+r/2) (r/2) x := by
      intro X
      simpa only [add_assoc,add_halves] using he (s+r/2) (r/2) (add_pos hs h) h X
    dsimp only [F]
    rw [he', he', add_sub_add_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add
      ((abs_add_le _ _).trans (add_le_add hg hb)) le_rfl) hr.1.le).trans
      (half_step_estimate hr.1 hr.2 hM hL hK h₀.le (abs_nonneg _) hc)
  have h₃ := sup_absorb h₁ h₂ (by positivity) (τ,0) ⟨⟨hτ,le_rfl⟩,mem_univ _⟩
  simp only [F,sub_zero] at h₃
  rw [div_mul_eq_mul_div, le_div_iff₀' hτ, mul_assoc 2]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hτ.le).trans h₃


theorem Restarts.spatialLip (he : Restarts ε u v) (hε : 0 < ε)
    (hu : OnStrips u) (hv : OnStrips v) (hl : FluxIncrements u v) : SpatialLip u := by
  intro a b ha
  obtain ⟨M,hM,hm⟩ := hu.bounded (a/2) b (half_pos ha)
  obtain ⟨L,hL,h⟩ := hl (a/2) b (half_pos ha)
  obtain ⟨τ,hτ,hτ',hc⟩ := short_sqrt (4*heatCost ε*L) (half_pos ha)
  have := heatCost_pos hε
  refine ⟨2*(2*heatCost ε*M * √τ + τ) / τ,by positivity,fun t ht x y => ?_⟩
  have h₀ : a/2 ≤ t-τ := by linarith [ht.1]
  have hs := (half_pos ha).trans_le h₀
  have hsub : Icc (t-τ) (t-τ+τ) ⊆ Icc (a/2) b :=
    Icc_subset_Icc h₀ (by simpa using ht.2)
  simpa using interior_increments hε hu hv he hs hτ hM (fun r hr => hm r (hsub hr))
    hL (fun r hr => h r (hsub hr)) hc x y

theorem FluxIncrements.spatialLip (hv : FluxIncrements u v) (hu : SpatialLip u) : SpatialLip v := by
  intro a b ha
  obtain ⟨M,hM,hm⟩ := hu a b ha
  obtain ⟨L,hL,hl⟩ := hv a b ha
  refine ⟨L*(M+1),by positivity,fun t ht x y => (hl t ht x y).trans ?_⟩
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hm t ht x y) le_rfl) hL

end PeriodicFronts

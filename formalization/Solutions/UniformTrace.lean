module
public import Solutions.ScalarOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform traces on the line for Lipschitz data

These trace bounds will be used only for the auxiliary smooth comparison
front. They are independent of the rough initial trace in the Cauchy theorem.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε t L K M T : ℝ} {E f g : ℝ → ℝ} {u v : ST} {Y : ℝ → D d}

def UniformTrace (u : ST) (f : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |u t x - f x| ≤ δ

theorem UniformTrace.ordered (hu : UniformTrace u f) (hv : UniformTrace v g) (h : f ≤ g)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, u t x - v t x ≤ δ := by
  filter_upwards [hu _ (half_pos hδ),hv _ (half_pos hδ)] with t ht ht'
  intro x
  linarith only [h x,(abs_le.mp (ht x)).2,(abs_le.mp (ht' x)).1]

theorem UniformTrace.of_error (hv : UniformTrace v f)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |u t x - v t x| ≤ δ) :
    UniformTrace u f := by
  intro δ hδ
  filter_upwards [he _ (half_pos hδ),hv _ (half_pos hδ)] with t hu hv'
  intro x
  rw [← sub_add_sub_cancel (u t x) (v t x) (f x)]
  exact (abs_add_le _ _).trans ((add_le_add (hu x) (hv' x)).trans (add_halves _).le)

theorem heat_uniform_trace (hε : 0 < ε) (hf : Continuous f) (hb : ∀ x, |f x| ≤ M)
    (hl : ∀ x y, |f y - f x| ≤ L * |y-x|) :
    UniformTrace (fun t => sweep (kernel ε t) f) f := by
  intro δ hδ
  have h₁ : Continuous (fun t => L * (2*ε*heatCost ε * √t)) := by fun_prop
  have h₂ := (h₁.tendsto 0).eventually_lt_const
    (show L * (2*ε*heatCost ε * √(0:ℝ)) < δ by simpa using hδ)
  filter_upwards [self_mem_nhdsWithin,h₂.filter_mono nhdsWithin_le_nhds] with t ht ha
  intro x
  have hp : 0 < t := ht
  have hi : Integrable (fun z => kernel ε t z * f (x-z)) :=
    by simpa only [one_mul] using bounded_product (heat_int hε hp) hf hb 1 x
  have hj := (heat_int hε hp).mul_const (f x)
  have hk : Integrable (fun z => |z| * kernel ε t z) := by
    refine (heat_moment_int hε hp).abs.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [abs_mul,abs_of_pos (heat_pos hε hp _)]
  have he : (∫ z, kernel ε t z * f x) = f x := by
    rw [integral_mul_const,heat_mass hε hp,one_mul]
  refine le_trans ?_ ha.le
  rw [sweep_flip,← he, ← integral_sub hi hj,← heat_first_moment hε hp,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub hj).abs (hk.const_mul _) fun z => ?_)
  change |kernel ε t z * f (x-z) - kernel ε t z * f x| ≤ L*(|z| * kernel ε t z)
  rw [← mul_sub,abs_mul,abs_of_pos (heat_pos hε hp z),← mul_assoc,mul_comm _ (kernel ε t z)]
  apply mul_le_mul_of_nonneg_left _ (heat_pos hε hp z).le
  simpa using hl x (x-z)

theorem scalarN_formula (hf : density (Y 0) =ᵐ[volume] f)
    (ε t x : ℝ) : scalarN ε Y t x =
      sweep (kernel ε t) f x + drift ε (ambientPath Y) t x := by
  have he := sweep_congr (EventuallyEq.refl _ (kernel ε t))
    (show raw (Y 0).val =ᵐ[volume] f from hf)
  unfold scalarN profile
  rw [he]

namespace Plan.Prescribed

theorem uniform_trace (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] f) (hf : Continuous f) (hb : ∀ x, |f x| ≤ M)
    (hl : ∀ x y, |f y - f x| ≤ L * |y-x|) :
    UniformTrace (scalarN ε Y) f := by
  apply UniformTrace.of_error (heat_uniform_trace hε hf hb hl)
  intro δ hδ
  filter_upwards [h.drift_zero hε hδ] with t ht
  intro x
  rw [scalarN_formula hi,add_sub_cancel_left]
  exact ht x

theorem drift_increment (h : Prescribed ε E Y) (hε : 0 < ε) (ht : 0 < t)
    (hL : ∀ r ∈ Ioc 0 t, |coeff Y r| ≤ L) (x y : ℝ)
    (hb : ∀ r ∈ Ioc 0 t, ∀ z, |scalarN ε Y r (y-z) - scalarN ε Y r (x-z)| ≤ K) :
    |drift ε (ambientPath Y) t y - drift ε (ambientPath Y) t x| ≤
      heatCost ε * (2*√t) * (L*K) := by
  have H := h.segment hε ht.le
  have hi := signal_int hε ht.le H.1
  obtain ⟨hk,he⟩ := singular_scaled ht.le (heatCost ε)
  rw [sub_zero] at he
  rw [drift,drift,← integral_sub (hi y) (hi x),← he,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae ((hi y).integrable.sub (hi x)).abs (hk.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have ha := sub_pos.mpr hr.2
  have hr' : r ∈ Ioc 0 t := ⟨hr.1,hr.2.le⟩
  have hf : (advect (ambientPath Y r) : ℝ → ℝ) =ᵐ[volume]
      flux (coeff Y) (scalarN ε Y) r := by
    filter_upwards [H.profile_flux hε hr'] with z hz
    rw [hz,mobility_eq (H.physical hε hr' z)]
    rfl
  have hv := flux_strips h.coeff_cont (h.onStrips hε)
  obtain ⟨D,_,hd⟩ := hv.uniform hr.1
  rw [signal,signal,sweep_congr (EventuallyEq.refl _ _) hf,← heatX_norm hε ha]
  exact sweep_increment (heatX_int hε ha) (hv.space hr.1) hd (fun z =>
    (flux_gap (hL _ hr') (h.bounds hε hr.1 _) (h.bounds hε hr.1 _)).trans
      (mul_le_mul_of_nonneg_left (hb _ hr' z) ((abs_nonneg _).trans (hL _ hr'))))

end Plan.Prescribed
end PeriodicFronts

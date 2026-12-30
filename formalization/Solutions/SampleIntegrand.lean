module
public import Solutions.LegIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Moving-argument limits for physical pressure and speed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M s τ e : ℝ} {b : ℕ → ℝ}

structure SampleIntegrand (A : Sample d) (τ : ℝ) (f : ℕ → ℝ → ℝ) (u : ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (f i)
  bounded : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t, |f i t| ≤ C
  limit_cont : ContinuousOn u band
  point : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (b : ℕ → ℝ),
    Tendsto (fun i => A.diffusionTime (j i) (b i)) atTop (𝓝 τ) →
    ∀ s ∈ band, Tendsto (fun i => sensor (A.Y (j i)) (b i)) atTop (𝓝 s) →
    Tendsto (fun i => f (j i) (b i)) atTop (𝓝 (u s))

theorem unit_integrand (A : Sample d) (τ : ℝ) :
    SampleIntegrand A τ (fun _ _ => 1) (fun _ => 1) :=
  ⟨fun _ => continuous_const,⟨1,Eventually.of_forall (fun _ _ => (abs_one (α := ℝ)).le)⟩,
    continuousOn_const,fun _ _ _ _ _ _ _ => tendsto_const_nhds⟩

namespace SampleLimit
variable (h : SampleLimit A W k M G)
include h

theorem reindex {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    SampleLimit (A.along j) W k M G :=
  ⟨⟨⟨fun i => h.legal.1.1 (j i),h.legal.1.2.1.comp hj,h.legal.1.2.2.comp hj⟩,
      fun i => h.legal.2 (j i)⟩,hj.eventually h.actual,h.readout,h.smooth.reindex hj⟩

theorem slope_limit (ht : Tendsto (fun i => A.diffusionTime i (b i)) atTop (𝓝 τ))
    (hs : s ∈ band) (hv : Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 s))
    (hy : y ∈ levels) :
    Tendsto (fun i => Plan.slope (A.Q i) (b i) y) atTop (𝓝 ((G τ).u y+(G τ).r s)) := by
  have hr : Tendsto (fun i => shift (A.Q i) (b i)) atTop (𝓝 ((G τ).r s)) :=
    (continuous_fst.tendsto _).comp (h.read_limit ht hs hv)
  have hu := h.smooth.values.along (x := (τ,y)) ⟨mem_univ _,levels_open hy⟩ tendsto_id
    (ht.prodMk_nhds (tendsto_const_nhds (x := y)))
  simp only [Function.uncurry,id_eq,h.legal.diffusion_eq,centered] at hu
  exact (hu.add hr).congr fun i => sub_add_cancel _ _

theorem measured_limit (ht : Tendsto (fun i => A.diffusionTime i (b i)) atTop (𝓝 τ))
    (hs : s ∈ band) (hv : Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 s))
    (hy : y ∈ levels) :
    Tendsto (fun i => A.measuredP y i (b i)) atTop (𝓝 ((G τ).P s y)) := by
  have hv' := h.slope_limit ht hs hv hy
  have hz := (tendsto_const_nhds (x := (1:ℝ))).div (hv'.const_mul (B y))
    (((h.valid τ).frozen_at hs).1 y hy).ne'
  refine hz.congr fun i => ?_
  change 1/(B y*Plan.slope (A.Q i) (b i) y) = 1/Plan.slope (A.Q i) (b i) y/B y
  simp only [div_eq_mul_inv,mul_inv,one_mul,mul_comm]

theorem pressure_integrand (τ : ℝ) (hy : y ∈ levels) :
    SampleIntegrand A τ (A.measuredP y) (fun s => (G τ).P s y) := by
  refine ⟨fun i => h.legal.measured_cont i hy,⟨1/k,?_⟩,(h.valid τ).P_cont hy,
    fun j hj b ht s hs hv => (h.reindex hj).measured_limit (b := b) ht hs hv hy⟩
  filter_upwards [h.pressure] with i hi t
  have ht := ((hi t).2 _ hy).1
  rw [abs_of_pos ht.1]
  exact ht.2

theorem speed_limit (ht : Tendsto (fun i => A.diffusionTime i (b i)) atTop (𝓝 τ))
    (hs : s ∈ band) (hv : Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 s))
    (he : Tendsto (fun i => electric (A.Y i) (b i)) atTop (𝓝 e)) :
    Tendsto (fun i => A.speed i (b i)) atTop (𝓝 (B ((G τ).z s)*F e)) := by
  have hz : Tendsto (fun i => A.z i (b i)) atTop (𝓝 ((G τ).z s)) :=
    (continuous_snd.tendsto _).comp (h.read_limit ht hs hv)
  have hm : Tendsto (fun i => inverseSlope (A.Q i) (b i) (A.z i (b i))*(2*A.ε i))
      atTop (𝓝 0) := by
    have ht' := h.legal.1.2.1.const_mul 2
    rw [mul_zero] at ht'
    refine small_mul_bounded (C := 1/k) ht' ?_
    filter_upwards [h.pressure] with i hi
    have hp := ((hi (b i)).2 _ (((h.legal.2 i).2.2.2 (b i)).2.2.1)).2
    rw [abs_of_pos hp.1]
    exact hp.2
  have hl := ((((B_cont.tendsto _).comp hz).mul (he.const_mul 7))).add hm
  rw [add_zero] at hl
  refine hl.congr fun i => ?_
  rw [h.legal.speed_eq,mul_comm (2*A.ε i)]
  rfl

end SampleLimit
end PeriodicFronts

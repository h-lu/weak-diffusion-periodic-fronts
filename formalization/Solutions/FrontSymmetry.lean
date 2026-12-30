module
public import Solutions.SlopeTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Symmetry and strict monotonicity of the comparison front
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε d a b t : ℝ} {u : ST} {A E : ℝ → ℝ} {Y : ℝ → D d}

def reflected (a : ℝ) (u : ST) : ST := fun t x => 1 - u t (a-x)

theorem ScalarEquation.reflected_deriv (h : ScalarEquation ε A u) (a : ℝ)
    (ht : 0 < t) (x : ℝ) : spatialD (reflected a u) t x = spatialD u t (a-x) := by
  obtain ⟨g,q,hd,hg⟩ := h.contact _ ht (a-x)
  have he := (hd.space.self_of_nhds.comp_const_sub a x).const_sub 1
  rw [neg_neg] at he
  exact he.deriv.trans hg

theorem ScalarEquation.reflect (h : ScalarEquation ε A u) (a : ℝ) :
    ScalarEquation ε A (reflected a u) := by
  have hr : ∀ t, 0 < t → ∀ x, reflected a u t x ∈ Icc (0:ℝ) 1 := by
    intro t ht x
    obtain ⟨hl,hh⟩ := h.range t ht (a-x)
    unfold reflected
    exact ⟨by linarith,by linarith⟩
  refine ⟨⟨continuousOn_const.sub (h.strips.cont.comp
    (continuous_fst.continuousOn.prodMk (continuousOn_const.sub continuous_snd.continuousOn))
    (fun p hp => ⟨hp.1,mem_univ _⟩)),?_⟩,hr,?_,?_⟩
  · intro s b hs
    exact ⟨1,zero_le_one,fun t ht x =>
      (abs_of_nonneg (hr t (hs.trans_le ht.1) x).1).le.trans (hr t (hs.trans_le ht.1) x).2⟩
  · intro t ht x
    obtain ⟨g,q,hd,hg⟩ := h.contact _ ht (a-x)
    refine ⟨fun y => g (a-y),-q,⟨(hd.time.const_sub 1).congr_deriv ?_,?_,
      hd.slope.comp_const_sub a x⟩,hg.trans (h.reflected_deriv a ht x).symm⟩
    · unfold reflected
      ring
    have hi : Tendsto (fun y => a-y) (𝓝 x) (𝓝 (a-x)) := tendsto_id.const_sub a
    filter_upwards [hi.eventually hd.space] with y hy
    exact ((hy.comp_const_sub a y).const_sub 1).congr_deriv (neg_neg _)
  intro T hT
  obtain ⟨C,hC,hb⟩ := h.slope T hT
  exact ⟨C,hC,fun t ht x => by rw [h.reflected_deriv a ht.1]; exact hb _ ht _⟩

theorem ScalarEquation.symmetric (h : ScalarEquation ε A u) (hε : 0 < ε)
    (hc : ContinuousOn A (Ici 0)) (hi : UniformTrace u (fun z => ref (z-d)))
    (ht : 0 < t) (x : ℝ) : u t (d-x) = 1-u t (d+x) := by
  have hf : UniformTrace (reflected (2*d) u) (fun z => ref (z-d)) := by
    intro δ hδ
    filter_upwards [hi _ hδ] with s hs
    intro z
    have he := hs (2*d-z)
    rw [show 2*d-z-d = -(z-d) by ring,ref_sym] at he
    rw [abs_le] at he ⊢
    unfold reflected
    constructor <;> linarith [he.1,he.2]
  have hl := h.le (h.reflect (2*d)) hε hc (fun _ hδ => hi.ordered hf le_rfl hδ) ht (d-x)
  have hr := (h.reflect (2*d)).le h hε hc (fun _ hδ => hf.ordered hi le_rfl hδ) ht (d-x)
  have he := le_antisymm hl hr
  rwa [reflected,show 2*d-(d-x) = d+x by ring] at he

theorem slope_symmetric {f : ℝ → ℝ} (hd : ∀ x, DifferentiableAt ℝ f x)
    (h : ∀ x, f (d-x) = 1 - f (d+x)) (x : ℝ) :
    deriv f (d-x) = deriv f (d+x) := by
  have hl := (hd (d-x)).hasDerivAt.comp_const_sub d x
  have hr := ((hd (d+x)).hasDerivAt.comp_const_add d x).const_sub 1
  rw [funext h] at hl
  exact neg_injective (hl.unique hr)

theorem positive_refD (x : ℝ) : 0 < refD x :=
  mul_pos (mul_pos (by norm_num) (ref_bounds x).1) (sub_pos.mpr (ref_bounds x).2)

theorem Plan.Prescribed.slope_pos (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : UniformTrace (spatialD (scalarN ε Y)) (fun x => refD (x-d)))
    (ht : 0 < t) (x : ℝ) : 0 < spatialD (scalarN ε Y) t x := by
  let v := spatialD (scalarN ε Y)
  have hv : OnStrips v := (h.regular hε).one
  obtain ⟨M,C,hM,hC,hd⟩ := h.slope_linear hε ht
  have h₀ : ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y, -v s y ≤ δ := by
    intro δ hδ
    filter_upwards [hi δ hδ] with s hs
    intro y
    unfold v
    linarith only [(abs_le.mp (hs y)).1,positive_refD (y-d)]
  have hn : ∀ s ∈ Ioc 0 t, ∀ y, 0 ≤ v s y := by
    intro s hs y
    apply neg_nonpos.mp
    exact linear_upper hε hM hC hv.neg hs.1
      (fun r hr z => (hd r ⟨hr.1,hr.2.trans hs.2⟩ z).neg) h₀ y
  obtain ⟨s,hs,hg⟩ := (Eventually.and (Ioo_mem_nhdsGT ht :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 t) (hi _ (half_pos (positive_refD (d-d))))).exists
  have hy : 0 < v s d := by
    unfold v
    linarith only [(abs_le.mp (hg d)).1,positive_refD (d-d)]
  exact linear_strict hε hs.1 hs.2 hv (fun _ hr => hd _ ⟨hs.1.trans hr.1,hr.2⟩)
    (fun _ hr => hn _ ⟨hs.1.trans_le hr.1,hr.2⟩) hy x

end PeriodicFronts

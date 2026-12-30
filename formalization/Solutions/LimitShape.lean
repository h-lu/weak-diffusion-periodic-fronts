module
public import Solutions.EntirePath
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-!
# The closed shape constraints on continuous representatives in the limit set
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η t : ℝ} {q : D d} {U : Evolution d} {x : X d} {f : ℝ → ℝ}

/-- The inequalities that pass to the limit before using the slope equation. -/
def LimitShape (d : ℝ) (f : ℝ → ℝ) : Prop :=
  Monotone f ∧ (∀ z, f (d-z) = 1-f (d+z)) ∧ ConcaveOn ℝ (Ioi d) f

theorem tendsto_of_monotone_ae {v : ℕ → ℝ → ℝ} (hf : Continuous f)
    (hm : ∀ n, Monotone (v n))
    (he : ∀ᵐ z, Tendsto (fun n => v n z) atTop (𝓝 (f z))) (z : ℝ) :
    Tendsto (fun n => v n z) atTop (𝓝 (f z)) := by
  have hd := Measure.dense_of_ae he
  rw [tendsto_order]
  constructor
  · intro a ha
    have h : IsOpen {y | a < f y} := isOpen_lt continuous_const hf
    obtain ⟨_,_,hb,hb'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds ha)
    obtain ⟨y,hy,hby⟩ := hd.exists_between hb.1
    exact ((show Tendsto (fun n => v n y) atTop (𝓝 (f y)) from hy).eventually_const_lt
      (hb' ⟨hby.1,hby.2.trans hb.2⟩)).mono fun n hn => hn.trans_le (hm n hby.2.le)
  intro a ha
  have h : IsOpen {y | f y < a} := isOpen_lt hf continuous_const
  obtain ⟨_,_,hb,hb'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds ha)
  obtain ⟨y,hy,hby⟩ := hd.exists_between hb.2
  exact ((show Tendsto (fun n => v n y) atTop (𝓝 (f y)) from hy).eventually_lt_const
    (hb' ⟨hb.1.trans hby.1,hby.2⟩)).mono fun n hn => (hm n hby.1.le).trans_lt hn

theorem limitShape_closed {v : ℕ → ℝ → ℝ} {u : ℕ → D d}
    (hf : Continuous f) (hv : f =ᵐ[volume] density q) (hu : Tendsto u atTop (𝓝 q))
    (hh : ∀ n, v n =ᵐ[volume] density (u n)) (hs : ∀ n, LimitShape d (v n)) :
    LimitShape d f := by
  obtain ⟨φ,_,he⟩ := density_subsequence hu
  have he' : ∀ᵐ z, Tendsto (fun n => v (φ n) z) atTop (𝓝 (f z)) := by
    filter_upwards [he,hv,ae_all_iff.mpr hh] with z hz hz' hz''
    simp_rw [hz',hz'']
    exact hz
  have hl := tendsto_of_monotone_ae hf (fun n => (hs (φ n)).1) he'
  refine ⟨fun a b hab => le_of_tendsto_of_tendsto (hl a) (hl b)
    (Eventually.of_forall fun n => (hs _).1 hab),?_,convex_Ioi _,?_⟩
  · intro z
    exact tendsto_nhds_unique (hl _) (((hl (d+z)).const_sub 1).congr fun i =>
      ((hs (φ i)).2.1 _).symm)
  intro a ha b hb α β hα hβ heq
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto (((hl a).const_mul α).add ((hl b).const_mul β)) (hl _)
    (Eventually.of_forall fun n => (hs (φ n)).2.2.2 ha hb hα hβ heq)

theorem Plan.Prescribed.limitShape {E : ℝ → ℝ} {Z : ℝ → D d} (h : Prescribed ε E Z)
    (hε : 0 < ε) (hi : density (Z 0) =ᵐ[volume] (fun z => ref (z-d))) (ht : 0 < t) :
    LimitShape d (scalarN ε Z t) := by
  have hc := h.centred hε hi
  have hd := (h.regular hε).contDiff ht
  have h₁ : ContDiff ℝ 1 (deriv (scalarN ε Z t)) := hd.deriv'
  refine ⟨(hc.inc t ht).monotone,hc.1 t ht,concaveOn_of_deriv2_nonpos' (convex_Ioi _)
    (hd.differentiable (by norm_num)).differentiableOn
    (h₁.differentiable (by norm_num)).differentiableOn ?_⟩
  exact fun _ hx => decreasing_right (fun _ _ hxy => h.slope_order hε hi ht hxy) hx


theorem Plan.Flow.omega_shape (h : Flow ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hx : x ∈ Plan.omega U q) (hf : Continuous f) (hv : f =ᵐ[volume] density (base x)) :
    LimitShape d f := by
  obtain ⟨a,ha,he⟩ := omega_sequence hx
  let b (i : ℕ) := max 1 (a i)
  have hb (i : ℕ) : 0 < b i := lt_max_of_lt_left one_pos
  have ha' : b =ᶠ[atTop] a :=
    (ha.eventually (eventually_ge_atTop 1)).mono fun i hi => max_eq_right hi
  have hy : Tendsto (fun i => evolveD hε hη q (b i)) atTop (𝓝 (base x)) := by
    refine (((continuous_base _).tendsto _).comp he).congr' ?_
    filter_upwards [ha'] with i hi
    rw [Function.comp_apply,← hi]
    exact h.base_positive hε hη _ (hb i)
  have hp := (evolveD_mild hε hη q).prescribed
  obtain ⟨Z,hZ,h₀⟩ := prescribed_exists hε hp.field_cont (compDatum d (field q)) (by
    rw [evolveD_zero,compDatum_field])
  have hsync := Companion.synchronizes hZ
  have hcomp := tendsto_of_tendsto_of_dist hy (hsync.comp (ha.congr' ha'.symm))
  exact limitShape_closed hf hv hcomp (fun n => hZ.version hε (hb n))
    (fun n => hZ.limitShape hε (by rw [h₀]; exact compDatum_density _ _) (hb n))

theorem LimitShape.right (h : LimitShape d f) (hf : Differentiable ℝ f) {z : ℝ} (hz : 0 < z) :
    deriv (deriv f) (d+z) ≤ 0 := by
  have ha := h.2.2.antitoneOn_deriv (fun x _ => hf x)
  let g := fun x => deriv f (max x (d+z/2))
  have hi : d < d+z/2 := lt_add_of_pos_right _ (half_pos hz)
  have hg : Antitone g := fun x y hxy => ha
    (hi.trans_le (le_max_right x _)) (hi.trans_le (le_max_right y _))
    (max_le_max hxy le_rfl)
  have he : deriv f =ᶠ[𝓝 (d+z)] g := by
    filter_upwards [Ioi_mem_nhds (show d+z/2 < d+z by linarith)] with x hx
    exact congrArg (deriv f) (max_eq_left (le_of_lt hx)).symm
  rw [he.deriv_eq]
  exact hg.deriv_nonpos

end PeriodicFronts

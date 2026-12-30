module
public import Solutions.LevelPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smooth limits for the anchored twice-integrated slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

open SpaceJet
variable {H : ℕ → ST} {u : ST} {g : ℝ → ℝ}

def shapePotential (g : ℝ → ℝ) (y : ℝ) :=
  anchored (anchored g) y * (-2/B y)

theorem shapeFactor_smooth : ContDiffOn ℝ ∞ (fun x => -2/B x) openLevels :=
  contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_id.pow 2)) (fun _ hy => (B_pos hy).ne')

theorem shapePotential_smooth (hg : ContDiffOn ℝ ∞ g openLevels) :
    ContDiffOn ℝ ∞ (shapePotential g) openLevels :=
  (level_primitive_smooth (level_primitive_smooth hg)).mul shapeFactor_smooth

theorem primitive_jet {m : ℕ} (hg : ContinuousOn g openLevels) (hy : y ∈ openLevels) :
    iteratedDeriv (m+1) (anchored g) y = iteratedDeriv m g y := by
  rw [iteratedDeriv_succ']
  refine Filter.EventuallyEq.iteratedDeriv_eq _ ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact (level_primitive_deriv hg hz).deriv

theorem SmoothLimit.primitive (h : SmoothLimit openLevels H u) :
    SmoothLimit openLevels (fun i t => anchored (H i t)) (fun t => anchored (u t)) := by
  refine ⟨fun i t => level_primitive_smooth (h.seq i t),fun t =>
    level_primitive_smooth (h.smooth t),?_⟩
  rintro (m|m) ⟨t,y⟩ hy
  · simp only [dx_zero,Function.uncurry]
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 (t,y)
    have hi : Tendsto Prod.fst l atTop := tendsto_fst
    have ht : Tendsto (fun z => z.2.1) l (𝓝 t) := continuousAt_fst.tendsto.comp tendsto_snd
    have hx : Tendsto (fun z => z.2.2) l (𝓝 y) := continuousAt_snd.tendsto.comp tendsto_snd
    apply moving_primitive (u := fun z => H z.1 z.2.1) hy.2 hx (h.smooth t).continuousOn
      (Eventually.of_forall (fun i => (h.seq _ _).continuousOn))
    intro x hx'
    exact h.values.along (x := (t,x)) ⟨mem_univ _,hx'⟩ (hi.comp tendsto_fst)
      ((ht.comp tendsto_fst).prodMk_nhds tendsto_snd)
  simp only [Function.uncurry,dx,primitive_jet (h.smooth t).continuousOn hy.2]
  refine (h.jets m _ hy).congr' ?_
  have hr := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 (t,y))
  filter_upwards [(continuousAt_snd.tendsto.comp hr).eventually (isOpen_Ioo.eventually_mem hy.2)]
    with p hp
  exact (primitive_jet (m := m) (h.seq p.1 p.2.1).continuousOn hp).symm

theorem SmoothLimit.potential (h : SmoothLimit openLevels H u) :
    SmoothLimit openLevels (fun i t => shapePotential (H i t)) (fun t => shapePotential (u t)) :=
  h.primitive.primitive.change isOpen_Ioo isOpen_Ioo contDiffOn_id shapeFactor_smooth
    (mapsTo_id _)

theorem SmoothLimit.box (h : SmoothLimit openLevels H u) (m : ℕ)
    (a : ℝ) {b : ℝ} (hb : b ∈ levels) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ τ ∈ Icc (-a) a, ∀ y ∈ Icc (0:ℝ) b,
      |iteratedDeriv m (H i τ) y - iteratedDeriv m (u τ) y| < δ := by
  have hs : Icc (-a) a ×ˢ Icc 0 b ⊆ plane openLevels := fun _ hp =>
    ⟨mem_univ _,levels_open ⟨hp.2.1,hp.2.2.trans_lt hb.2⟩⟩
  have hc := (h.jets m).compact hs (isCompact_Icc.prod isCompact_Icc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc _ hd] with i hi t ht y hy
  rw [← Real.dist_eq,dist_comm]
  exact hi (t,y) ⟨ht,hy⟩

end PeriodicFronts

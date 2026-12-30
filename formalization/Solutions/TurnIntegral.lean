module
public import Solutions.BranchIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integral convergence over arbitrary actual turns
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M τ : ℝ}
  {m v u w : ℝ → ℝ} {a b c : ℕ → ℝ} {f : ℕ → ℝ → ℝ}

theorem leg_margin (W : Window) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < W.short*min x (1-x) := mul_pos W.pos (lt_min hx.1 (sub_pos.mpr hx.2))

namespace SampleTurn
variable (ht : SampleTurn A W τ a b c) (h : SampleLimit A W k M G)
  (hs : floorS d < sLow) (hu : SampleIntegrand A τ f u)
include ht h hs hu

theorem left_integral (ho : Outer m v) :
    Tendsto (fun i => ∫ t in (a i)..(b i), f i t) atTop
      (𝓝 (-(∫ s in band, legFactor (G τ) u m s))) := by
  obtain ⟨ha,hb,_⟩ := ht.endpoints h.legal
  obtain ⟨_,hf⟩ := hu.bounded
  have hg := ho.select_left.cont_factor (h.valid τ) hu.limit_cont
  rw [← band_primitive hg,neg_sub]
  refine h.legal.leg_limit hg ha hb (fun i => (ht.turns i).1) hu.cont hf
    ((h.rates hs).mono fun _ hi t => (hi t).1) ?_
  intro x hx
  let u := fun i => legTimeAt (a i) (b i) x
  have hm := leg_margin W hx
  have he (i : ℕ) := leg_interior (ht.turns i).1 hx
  refine h.residual hs hu ho.select_left (ht.interior_time h.legal (u := u) ?_) ?_
  · intro i
    unfold u
    constructor <;> linarith only [hm,(he i).1,(he i).2,(ht.legs i).2]
  intro δ hd
  filter_upwards [h.core hs (lt_min hd hm)] with i hi
  obtain ⟨h₁,h₂⟩ := (hi _ _ _ (ht.turns i) (u i)).1
    ((add_le_add_right (min_le_right _ _) _).trans (he i).1)
    ((add_le_add_right (min_le_right _ _) _).trans (he i).2)
  exact ⟨h₁,h₂.trans_le (min_le_left _ _)⟩

theorem right_integral (ho : Outer m v) :
    Tendsto (fun i => ∫ t in (b i)..(c i), f i t) atTop
      (𝓝 (∫ s in band, legFactor (G τ) u v s)) := by
  obtain ⟨_,hb,hc⟩ := ht.endpoints h.legal
  obtain ⟨_,hf⟩ := hu.bounded
  have hg := ho.select_right.cont_factor (h.valid τ) hu.limit_cont
  rw [← band_primitive hg]
  refine h.legal.leg_limit hg hb hc (fun i => (ht.turns i).2.1) hu.cont hf
    ((h.rates hs).mono fun _ hi t => (hi t).1) ?_
  intro x hx
  let u := fun i => legTimeAt (b i) (c i) x
  have hm := leg_margin W hx
  have he (i : ℕ) := leg_interior (ht.turns i).2.1 hx
  refine h.residual hs hu ho.select_right (ht.interior_time h.legal (u := u) ?_) ?_
  · intro i
    unfold u
    constructor <;> linarith only [hm,(he i).1,(he i).2,(ht.legs i).1]
  intro δ hd
  filter_upwards [h.core hs (lt_min hd hm)] with i hi
  obtain ⟨h₁,h₂⟩ := (hi _ _ _ (ht.turns i) (u i)).2
    ((add_le_add_right (min_le_right _ _) _).trans (he i).1)
    ((add_le_add_right (min_le_right _ _) _).trans (he i).2)
  exact ⟨h₁,h₂.trans_le (min_le_left _ _)⟩

theorem integral (hw : Speed w) :
    Tendsto (fun i => ∫ t in (a i)..(c i), f i t)
      atTop (𝓝 (∫ s in band, w s*(G τ).j s*u s)) := by
  obtain ⟨m,v,ho,rfl⟩ := hw.1
  have hl := ht.left_integral h hs hu ho
  have hr := ht.right_integral h hs hu ho
  have he := hl.add hr
  have hi := (ho.select_left.cont_factor (h.valid τ) hu.limit_cont).integrableOn_compact
    (μ := volume) (show IsCompact band from isCompact_Icc)
  have hj := (ho.select_right.cont_factor (h.valid τ) hu.limit_cont).integrableOn_compact
    (μ := volume) (show IsCompact band from isCompact_Icc)
  rw [neg_add_eq_sub,← integral_sub hj hi] at he
  have hh : EqOn (fun s => legFactor (G τ) u v s-legFactor (G τ) u m s)
      (fun s => speedSum m v s*(G τ).j s*u s) band := by
    intro s hv
    dsimp only [legFactor,speedSum]
    rw [abs_of_neg (ho.signs hv).1,div_neg]
    ring
  rw [setIntegral_congr_fun (show MeasurableSet band from measurableSet_Icc) hh] at he
  exact he.congr fun i => intervalIntegral.integral_add_adjacent_intervals
    ((hu.cont i).intervalIntegrable _ _) ((hu.cont i).intervalIntegrable _ _)


omit hu

theorem duration (hw : Speed w) :
    Tendsto (fun i => c i-a i) atTop (𝓝 ((G τ).travel w)) := by
  have he := ht.integral h hs (unit_integrand A τ) hw
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one,Shape.travel] using he

theorem pressure (hw : Speed w) (hy : y ∈ levels) :
    Tendsto (fun i => ∫ t in (a i)..(c i), A.measuredP y i t)
      atTop (𝓝 ((G τ).travel w * (G τ).mean w y)) := by
  rw [(h.valid τ).mean_mul hw]
  exact ht.integral h hs (h.pressure_integrand τ hy) hw

end SampleTurn
end PeriodicFronts

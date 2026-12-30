module
public import Solutions.RegionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise and integrated bounds for the invariant probability density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open LevelTransition
local notation "lv" => volume.restrict (Ico (0:ℝ) 1)
variable {v g : ℝ → ℝ}

structure Law (d : ℝ) (f : Shape) (w v : ℝ → ℝ) : Prop where
  valid : f.Valid d
  speed : Speed w
  region : Region d f
  inv : LevelTransition.Invariant (Q f w) v

theorem unique_law (hf : f.Valid d) (hw : Speed w) (hn : Near d) :
    ∃ v, Law d f w v ∧ ∀ u, Law d f w u → EqOn v u levels := by
  obtain ⟨v,hv,he⟩ := density hf hw hn
  exact ⟨v,⟨hf,hw,Or.inl hn,hv⟩,fun u hu => he u hu.inv⟩

theorem law_of_region (hf : f.Valid d) (hw : Speed w) (hr : Region d f) :
    ∃ v, Law d f w v := by
  obtain ⟨v,hv,_⟩ := unique_density (Region.normalized hf hw hr) (r := 1/5)
    ⟨by norm_num,by norm_num⟩ (fun _ hy _ hx => Region.minorant hf hw hr hy hx)
  exact ⟨v,hf,hw,hr,hv⟩

def cap (f : Shape) := 4/B (f.z sLow)

namespace Law
variable (h : Law d f w v)
include h

theorem cap_pos : 0 < cap f :=
  div_pos (by norm_num) (B_pos (levels_open (h.valid.level low_band)))

theorem transition : Rows (Q f w) 1 (cap f) := Region.normalized h.valid h.speed h.region

theorem int : IntegrableOn v levels := h.inv.prob.1

theorem prob : (∫ x in levels, v x) = 1 := h.inv.prob.2.2

theorem bounds (hx : x ∈ levels) :
    (2/5)*(1-x) ≤ v x ∧ v x ≤ cap f*(1-x) := by
  obtain ⟨ha,hb⟩ := h.inv.comparable h.transition (r := 1/5)
    (fun _ hy _ ht => Region.minorant h.valid h.speed h.region hy ht) hx
  unfold common at ha
  exact ⟨by linarith only [ha],hb⟩

theorem pos (hx : x ∈ levels) : 0 < v x :=
  (mul_pos (by norm_num) (sub_pos.mpr hx.2)).trans_le (h.bounds hx).1

theorem bounded (hx : x ∈ levels) : v x ≤ cap f :=
  (h.bounds hx).2.trans (mul_le_of_le_one_right h.cap_pos.le (sub_le_self _ hx.1))

theorem drop (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    v y ≤ 5/3*v x :=
  h.inv.ratio h.transition (fun _ hz => Region.ratio h.valid h.speed h.region hz hx hy hxy) hy hx

theorem cont : ContinuousOn v levels := by
  have hc : ContinuousOn (transport (Q f w) v) levels := by
    refine continuousOn_of_dominated (bound := fun y => v y * cap f)
      (fun _ hx => (h.transition.at_level h.int hx).aestronglyMeasurable)
      (fun x hx => ?_) (h.int.mul_const _) ?_
    · filter_upwards [ae_level] with y hy
      rw [norm_mul,Real.norm_of_nonneg (h.pos hy).le]
      exact mul_le_mul_of_nonneg_left (h.transition.norm_le hy hx) (h.pos hy).le
    exact ae_level.mono (fun y hy => continuousOn_const.mul (Q_row_cont h.valid h.speed hy))
  exact hc.congr (fun _ hx => (h.inv.fixed _ hx).symm)

theorem weighted (hg : ContinuousOn g levels)
    (hi : IntegrableOn (fun x => (1-x)*g x) levels) :
    IntegrableOn (fun x => v x * g x) levels :=
  weighted_row_integrable h.cont hg (fun _ hx => ⟨(h.pos hx).le,(h.bounds hx).2⟩) hi

theorem bounded_mul (hg : ContinuousOn g levels) (hb : ∀ x ∈ levels, |g x| ≤ a) :
    IntegrableOn (fun x => v x * g x) levels :=
  Integrable.mul_bdd h.int (hg.aestronglyMeasurable measurableSet_Ico)
    (ae_level.mono fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)

theorem U_int : IntegrableOn (fun x => v x*U f w x) levels := by
  apply h.bounded_mul (a := 1/(525/1000)) (U_cont h.valid h.speed)
  intro x hx
  rw [abs_of_pos (U_pos h.valid h.speed hx)]
  exact U_upper h.valid h.speed hx

theorem V_int : IntegrableOn (fun x => v x*V f w x) levels := by
  apply h.bounded_mul (a := 1/(525/1000)) (V_cont h.valid h.speed)
  intro x hx
  rw [abs_of_pos (V_pos h.valid h.speed hx)]
  exact V_upper h.valid h.speed hx

theorem atoms (hx : x ∈ levels) :
    419/1000*(∫ y in levels, v y*U f w y)*K (f.z sLow) x +
    466/1000*(∫ y in levels, v y*V f w y)*K (f.z sHigh) x ≤ v x :=
  h.inv.two_atoms h.transition h.U_int h.V_int
    (fun _ hy _ ht => Region.lower h.valid h.speed h.region hy ht) hx

end Law

end Reset

end PeriodicFronts

module
public import Solutions.TrialPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The interior mass as a strictly ordered function of the crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


/-- For negative crossings only the sign is used. This extension is strictly
increasing and agrees with the physical integral on the positive interval. -/
def content (f : Shape) (w : ℝ → ℝ) (p z : ℝ) :=
  (∫ x in (0:ℝ)..max 0 z, velocity f w x p) + min 0 z

def amount (f : Shape) (w : ℝ → ℝ) (δ p : ℝ) := content f w p (cross f w δ p)

theorem level_max (hx : x ∈ openLevels) : max 0 x ∈ levels :=
  ⟨le_max_left _ _,max_lt zero_lt_one hx.2⟩

theorem content_pos_side (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hz : 0 ≤ z) :
    content f w p z = ∫ x in Ico 0 z, velocity f w x p := by
  rw [content,max_eq_right hz,min_eq_left hz,add_zero,intervalIntegral.integral_of_le hz,
    integral_Ico_eq_integral_Ioc]

theorem content_neg_side (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hz : z ≤ 0) :
    content f w p z = z := by
  rw [content,max_eq_left hz,min_eq_right hz,intervalIntegral.integral_same,zero_add]

theorem Curve.content_cont {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set E} {P L Y : E → ℝ} (h : Curve d w G) (hL : ContinuousOn L S)
    (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ openLevels) :
    ContinuousOn (fun e => content (G (L e)) w (P e) (Y e)) S := by
  refine (param_primitive (F := fun e x => velocity (G (L e)) w x (P e))
    (L := fun e => max 0 (Y e)) (I := levels) (continuousOn_const.sup hY) ?_ ?_).add
      (continuousOn_const.inf hY)
  · intro e he
    have hx := level_max (hy _ he)
    change uIcc 0 (max 0 (Y e)) ⊆ levels
    rw [uIcc_of_le hx.1]
    exact fun _ hz => ⟨hz.1,hz.2.trans_lt hx.2⟩
  exact h.vel (L := fun z => L z.1) (P := fun z => P z.1) (Y := Prod.snd)
    (hL.comp (s := S ×ˢ levels) continuous_fst.continuousOn fun _ h => h.1)
    continuous_snd.continuousOn
    (hP.comp (s := S ×ˢ levels) continuous_fst.continuousOn fun _ h => h.1)
    (fun _ h => levels_open h.2) (fun _ h => hp _ h.1)

theorem Curve.amount_cont {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set E} {P L : E → ℝ} (h : Curve d w G) (hδ : 0 < δ)
    (hL : ContinuousOn L S) (hP : ContinuousOn P S) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => amount (G (L e)) w δ (P e)) S :=
  h.content_cont hL hP (h.cross_cont hδ hL hP hp) hp
    (fun _ he => cross_mem (h.valid _) h.speed hδ (hp _ he))

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem vel_cont (hp : 0 < p) : ContinuousOn (fun x => velocity f w x p) levels :=
  (constant_curve hf hw).vel (L := fun _ => 0) (P := fun _ => p) (Y := id)
    continuousOn_const continuousOn_id continuousOn_const (fun _ h => levels_open h) (fun _ _ => hp)

theorem vel_int (hp : 0 < p) (hz : z ∈ levels) :
    IntegrableOn (fun x => velocity f w x p) (Ico 0 z) :=
  ((vel_cont hf hw hp).mono (show Icc 0 z ⊆ levels from
    fun _ h => ⟨h.1,h.2.trans_lt hz.2⟩)).integrableOn_compact isCompact_Icc |>.mono_set
      Ico_subset_Icc_self

theorem content_inc (hp : 0 < p) : StrictMonoOn (content f w p) openLevels := by
  have hh := primitive_incr (vel_cont hf hw hp)
    fun _ hx => velocity_pos hf hw (levels_open hx) hp
  intro x hx y hy h
  unfold content
  rcases lt_or_ge 0 y with he|he
  · exact add_lt_add_of_lt_of_le (hh (level_max hx) (level_max hy)
      ((max_lt he h).trans_le (le_max_right _ _))) (min_le_min le_rfl h.le)
  rw [max_eq_left (h.le.trans he),max_eq_left he,min_eq_right (h.le.trans he),min_eq_right he]
  exact add_lt_add_right h _

theorem content_anti (hz : z ∈ openLevels) : AntitoneOn (fun p => content f w p z) (Ioi 0) := by
  intro p hp q hq h
  change content f w q z ≤ content f w p z
  rcases le_total 0 z with he|he
  · have hv : z ∈ levels := ⟨he,hz.2⟩
    rw [content_pos_side _ _ _ he,content_pos_side _ _ _ he]
    exact setIntegral_mono_on (vel_int hf hw hq hv) (vel_int hf hw hp hv)
      measurableSet_Ico (fun _ h' => (velocity_anti hf hw
        (levels_open ⟨h'.1,h'.2.trans hz.2⟩)).antitoneOn hp hq h)
  rw [content_neg_side _ _ _ he,content_neg_side _ _ _ he]

theorem amount_anti (hδ : 0 < δ) : StrictAntiOn (amount f w δ) (Ioi 0) := by
  intro p hp q hq h
  exact (content_inc hf hw hq (cross_mem hf hw hδ hq) (cross_mem hf hw hδ hp)
    (cross_anti hf hw hδ hp hq h)).trans_le
      (content_anti hf hw (cross_mem hf hw hδ hp) hp hq h.le)

theorem amount_cont (hδ : 0 < δ) : ContinuousOn (amount f w δ) (Ioi 0) :=
  (constant_curve hf hw).amount_cont (L := fun _ => 0) (P := id)
    hδ continuousOn_const continuousOn_id (fun _ h => h)

end TrialFlow

end PeriodicFronts

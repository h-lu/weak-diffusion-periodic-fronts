module
public import Solutions.PowerHardyIntegrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exterior test along the whole upper projection segment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {e : ℝ}

theorem upper (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (he : 0 < e) (ht : ∀ x ∈ levels, e < press f w x)
    (h : center d f w < project d f w)
    (hp : p ∈ Icc (project d f w) (press f w (f.z sLow))) :
    Criterion d f w e p (JointMass.cost d f w + gap d*(p-project d f w)) := by
  obtain ⟨x,hx,heq⟩ := (project_spec hf hw).1
  have hb : e < project d f w := heq ▸ ht x ⟨hx.1,hx.2.trans_lt (hf.level low_band).2⟩
  refine criterion hf hw hn hr (project_pos hf hw) hp.1 hp.2 he (hb.trans_le hp.1)
    (fun x hx => (ht x hx).le) ?_
  rw [UpperPrice.loss]
  linarith only [JointMass.above hn hf hw h]

theorem observed (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ)
    (h : center d (G t) w < project d (G t) w)
    (hp : p ∈ Icc (project d (G t) w) (press (G t) w ((G t).z sLow))) :
    Criterion d (G t) w (1/Ceiling.scaled d) p
      (JointMass.cost d (G t) w + gap d*(p-project d (G t) w)) :=
  upper hn (ho.1 t) hw (occurs_regular ho hn.low hw t)
    (one_div_pos.mpr (Ceiling.scaled_pos hn.low))
    (fun _ hx => Ceiling.scaled_pressure ho hn.low hw t hx) h hp

theorem peak (h : Recur.Peak d w G) (hp : center d (G 0) w < project d (G 0) w) :
    let g := G 0
    Criterion d g w (1/Ceiling.scaled d) (project d g w) (JointMass.cost d g w) ∧
    Criterion d g w (1/Ceiling.scaled d) (press g w (g.z sLow)) (JointMass.total d g w) := by
  have hu := CutCost.project_above (h.occurs.1 0) h.speed hp
    (right_mem_Icc.mpr ((h.occurs.1 0).level low_band).1)
  constructor
  · simpa only [sub_self,mul_zero,add_zero] using
      observed h.near h.speed h.occurs 0 hp (left_mem_Icc.mpr hu)
  rw [JointMass.total,JointMass.increment,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact observed h.near h.speed h.occurs 0 hp (right_mem_Icc.mpr hu)

end PowerHardy

end PeriodicFronts

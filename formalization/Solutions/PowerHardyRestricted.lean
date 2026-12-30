module
public import Solutions.PowerHardyLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure loss on the positive side of the reference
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

def Restricted (d : ℝ) (f : Shape) (w : ℝ → ℝ) (e p t : ℝ) : Prop :=
  ∀ τ m a b k T, Fits (p/e) τ m a b k → 0 ≤ T → OneCover d f w e p τ T →
    k*((1+f.z sLow)*e/(p-e)) * (t/2) ≤
      (1-f.z sLow)*m^2 + energy f e p T*(TrialFlow.trial d f w).No^2

theorem weaken (he : 0 < e) (hp : e < p) (hz : 0 ≤ f.z sLow)
    (h : Restricted d f w e p q) (ht : t ≤ q) : Restricted d f w e p t := by
  intro τ m a b k T hk hT hW
  have hd := sub_pos.mpr hp
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht two_pos.le)
    (mul_nonneg hk.gain (by positivity))).trans (h _ _ _ _ _ _ hk hT hW)

theorem restricted (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hq : 0 < q) (hqp : q ≤ p) (hl : p ≤ press f w (f.z sLow)) (he : 0 < e)
    (hp : e < p) (ht : ∀ x ∈ levels, e ≤ press f w x) :
    Restricted d f w e p (UpperPrice.loss d f w p q) := by
  intro τ m a b k T h hT hW
  have hz := hf.level low_band
  have hd := sub_pos.mpr hp
  have h₁ : drop f w e p (f.z sLow) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hd.le
  have hh := add_pos_of_pos_of_nonneg one_pos hz.1
  have h₂ : 0 ≤ energy f e p T := div_nonneg hT (mul_nonneg hh.le (sq_nonneg _))
  have ha := one_sided h hz.2 h₁ (fun x hx => drop_rate hn hf hw hr hx e p)
    (slope_cont hn hf hr e p) (fun x hx => drop_le hp (ht _ (outer_mem hf hx)))
    ((outside_int hn hf hw hr).const_mul (energy f e p T)) (charge_int hf hw hq e p)
    (fun x hx => mul_nonneg h₂ (outside_nonneg hn hf hw hx))
    (fun x hx => local_energy hn hf hw hp hW hx)
    (fun x hx => charge_bound hf hw hx hq hqp he hp)
  rw [integral_const_mul,← outside_square hn hf hw,charge_total hf hw hq,← mul_assoc] at ha
  exact ha

theorem floor_project (h : Recur.Peak d w G) :
    1/Ceiling.scaled d < project d (G 0) w := by
  obtain ⟨x,hx,he⟩ := (project_spec (h.occurs.1 0) h.speed).1
  rw [← he]
  exact Ceiling.scaled_pressure h.occurs h.near.low h.speed 0
    ⟨hx.1,hx.2.trans_lt ((h.occurs.1 0).level low_band).2⟩

theorem peak_loss (h : Recur.Peak d w G)
    (hp : p ∈ Icc (project d (G 0) w) (press (G 0) w ((G 0).z sLow))) :
    let g := G 0
    Restricted d g w (1/Ceiling.scaled d) p
      (UpperPrice.loss d g w p (project d g w)) :=
  restricted h.near (h.occurs.1 0) h.speed (occurs_regular h.occurs h.near.low h.speed 0)
    (project_pos (h.occurs.1 0) h.speed) hp.1 hp.2
    (one_div_pos.mpr (Ceiling.scaled_pos h.near.low)) ((floor_project h).trans_le hp.1)
    (fun _ hx => (Ceiling.scaled_pressure h.occurs h.near.low h.speed 0 hx).le)

end PowerHardy

end PeriodicFronts

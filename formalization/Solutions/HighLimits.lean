module
public import Solutions.HighBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Common positive factors and an interior speed floor for each cell
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {J L : ℝ}

structure Limits (d : ℝ) (f : Shape) (w : ℝ → ℝ) (X H s J c : ℝ) : Prop where
  zone : Zone d f w
  limit : distance (f.z sLow) ≤ X
  height : 0 ≤ H
  variation : X/4+7/10 ≤ H^2
  scale : 0 ≤ s
  support : s ≤ lowP d f w*Sweep.reach f
  bound : ObservedCut.Global d f w J
  caps : RationalResponse.Caps d f w J c

def gainAt (t : ℝ) := 525/548*(2*(t+t^3/3+t^5/5))

def Floor (r t : ℝ) : Prop :=
  t = 0 ∨ 2*t*(449/1000) ≤ (1-t)*(133/100)*(99998/100000-r)

variable (h : Zone d f w)
include h

theorem Zone.gain (ht : t ∈ Ico 0 1) (ht' : Floor r t) (hv : v ≤ gainAt t)
    (hy : y ∈ Ico 0 (f.z sLow)) (he : y ≤ r) :
    v ≤ press f w y * (B y*Sweep.reach f) := by
  have hu := TrialFlow.short (h.valid.level low_band) hy
  have hh := mul_pos (press_pos h.valid h.speed hu)
    (mul_pos (B_pos (levels_open hu)) (Sweep.reach_pos h.valid))
  rcases ht' with h₀|h₁
  · rw [h₀,gainAt] at hv
    norm_num at hv
    exact hv.trans hh.le
  have ha := sub_pos.mpr ht.2
  have hr : 0 ≤ 99998/100000-r := nonneg_of_mul_nonneg_right
    ((by have := ht.1; positivity : (0:ℝ) ≤ 2*t*(449/1000)).trans h₁)
      (mul_pos ha (by norm_num))
  refine hv.trans (Residual.level_gain h.valid hy he ht ?_ h.speed)
  exact (mul_le_mul_of_nonneg_left h.mass.2 (mul_nonneg two_pos.le ht.1)).trans
    (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left h.reach ha.le)
      (sub_le_sub h.crossing le_rfl) hr (mul_pos ha (Sweep.reach_pos h.valid)).le))

omit h in
theorem limits (h : Zone d f w) (hx : distance (f.z sLow) ≤ X)
    (hH : 0 ≤ H) (hh : X/4+7/10 ≤ H^2) (hs : Threshold (distance (f.z sLow)) s)
    (hl : 0 < L) (ht : X/4+1/60 ≤ L^2)
    (hc : 14/25*L ≤ c) (hj : min (798/1000) c ≤ J) :
    Limits d f w X H s J c := by
  obtain ⟨ha,hb⟩ := h.sharp_caps hl (by linarith only [ht,hx]) hc hj
  refine ⟨h,hx,hH,hh,by linarith only [hs.base],?_,ha,hb⟩
  rw [lowP,min_mul_of_nonneg _ _ (Sweep.reach_pos h.valid).le]
  exact le_min (h.center_scale hs) (h.project_scale hs)

end HighZone

end PeriodicFronts

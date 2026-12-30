module
public import Solutions.GridRoomBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Subdividing a frame without losing any boundary points
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band} {S : Frame}

theorem separate_cap (ha : Excluded ⟨⟨i,n⟩,Q,R⟩) (hb : Excluded ⟨⟨n,j⟩,Q,R⟩)
    (hn : n ≤ base) : Excluded ⟨⟨i,j⟩,Q,R⟩ := by
  intro d w G hp h
  rcases Hit.split h.cap n with hi|hj
  · exact ha hp ⟨hi,h.radius,h.reach,hn⟩
  exact hb hp ⟨hj,h.radius,h.reach,h.cap_le⟩

theorem separate_radius (ha : Excluded ⟨P,⟨i,n⟩,R⟩) (hb : Excluded ⟨P,⟨n,j⟩,R⟩) :
    Excluded ⟨P,⟨i,j⟩,R⟩ := by
  intro d w G hp h
  rcases Hit.split h.radius n with hi|hj
  · exact ha hp ⟨h.cap,hi,h.reach,h.cap_le⟩
  exact hb hp ⟨h.cap,hj,h.reach,h.cap_le⟩

theorem separate_reach (h : Excluded ⟨P,Q,R⟩) (he : Frame.reachOK ⟨P,Q,R⟩ = true) :
    Excluded ⟨P,Q,⟨i,j⟩⟩ := fun _ _ _ hp hx => h.pair he hp hx.cap hx.radius

theorem impossible_radius (he : S.cap.hi < S.radius.lo) : Excluded S := by
  intro d w G hp h
  exact (strict he).not_ge (h.radius.1.trans
    ((cap_exterior hp.near (hp.occurs.1 0)).trans h.cap.2))

end Grid

end PeriodicFronts

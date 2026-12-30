module
public import Solutions.RecurJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sequential compactness within one class of realized trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open SpaceJet
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {P : ℕ → ℝ → Shape}

def Family (d : ℝ) (W : Window) (k M : ℝ) (G : ℝ → Shape) : Prop :=
  ∃ A : Sample d, SampleLimit A W k M G

theorem Family.read (h : Family d W k M G) (t : ℝ) : Readout d k M (G t) :=
  h.choose_spec.readout t

theorem Family.occurs (h : Family d W k M G) : Occurs d G := h.choose_spec.occurs

theorem Family.translate (h : Family d W k M G) (r : ℝ) :
    Family d W k M (fun t => G (r+t)) := by
  obtain ⟨A,h⟩ := h
  let Z : Sample d := {A with origin := fun i => A.origin i + r / A.ε i}
  have he (i : ℕ) (t : ℝ) : Z.deviation i t = A.deviation i (r+t) := by
    simp only [Z,Sample.deviation,Sample.physicalTime,add_div,add_assoc]
  refine ⟨Z,h.legal,h.actual,fun t => h.readout _,fun i t => ?_,fun t => h.smooth.smooth _,?_⟩
  · rw [he]; exact h.smooth.seq _ _
  intro n
  have hc := (h.smooth.jets n).compose
    (u := plane openLevels) (f := fun p : ℝ × ℝ => (r+p.1,p.2))
    (fun _ _ => (continuousAt_const.add continuousAt_fst).prodMk_nhds continuousAt_snd)
    (fun _ hp => ⟨mem_univ _,hp.2⟩)
  rw [show Z.deviation = fun i t => A.deviation i (r+t) from funext fun i => funext (he i)]
  exact hc

theorem realize (h : ∀ i, Family d W k M (P i)) :
    ∃ A : Sample d, A.Legal W ∧
      (∀ i t, Reading d k M (centered (A.Q i) t) (sensor (A.Y i) t)
        (shift (A.Q i) t) (A.z i t)) ∧
      ∀ i, Close i (fun t => (P i t).u) (A.deviation i) := by
  unfold Family at h
  choose X hX using h
  have ha (i : ℕ) := (hX i).legal.1
  choose σ hσ using fun i =>
    (((ha i).2.1.eventually_lt_const (tol_pos i)).and
      (((ha i).2.2.eventually_lt_const (tol_pos i)).and
        ((hX i).actual.and (close_ev (hX i).smooth i)))).exists
  let A : Sample d := ⟨fun i => (X i).ε (σ i),fun i => (X i).η (σ i),
    fun i => (X i).origin (σ i),fun i => (X i).Y (σ i),
    fun i => (X i).Q (σ i),fun i => (X i).z (σ i)⟩
  exact ⟨A,⟨⟨fun i => (ha i).1 (σ i),squeeze_zero (fun i => ((ha i).1 _).1.le)
    (fun i => (hσ i).1.le) tol_limit,squeeze_zero (fun i => ((ha i).1 _).2.le)
    (fun i => (hσ i).2.1.le) tol_limit⟩,fun i => (hX i).legal.2 _⟩,
    fun i => (hσ i).2.2.1,fun i => (hσ i).2.2.2⟩

theorem compact (hs : floorS d < sLow) (h : ∀ i, Family d W k M (P i)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ U, Family d W k M U ∧
      SmoothLimit openLevels (fun j t => (P (i j) t).u) (fun t => (U t).u) := by
  obtain ⟨A,hA,ha,hc⟩ := realize h
  obtain ⟨i,hi,g,hg⟩ := hA.compact_deviation hs
  have he : ∀ᶠ j in atTop, ∀ t, Reading d k M (centered ((A.along i).Q j) t)
      (sensor ((A.along i).Y j) t) (shift ((A.along i).Q j) t) ((A.along i).z j t) :=
    Eventually.of_forall fun j => ha (i j)
  choose U hU hu using (hA.along hi).limit_shape hg he
  rw [show g = fun t => (U t).u from (funext hu).symm] at hg
  exact ⟨i,hi,U,⟨A.along i,hA.along hi,he,hU,hg⟩,
    transfer hi.tendsto_atTop hg (fun j t => ((h (i j)).read t).regular.smooth)
      (fun j => hc (i j))⟩

end Recur

end PeriodicFronts

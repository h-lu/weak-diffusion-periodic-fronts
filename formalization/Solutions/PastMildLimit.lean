module
public import Solutions.PastUniformStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The physical first variation satisfies the linear integral law on every strip
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

namespace Family
variable {P : Family d}

theorem Valid.strip (hp : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n) (a b : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ i in horizon, UniformBound (P.vectors Φ n i).h a b C ∧
      UniformBound (P.currents Φ n i) a b C := by
  have h := hp.control hε hη hc hn
  have hb := uniform_strip
    (P := fun C i t => ∀ x, |(P.vectors Φ n i).h t x| ≤ C ∧ |P.currents Φ n i t x| ≤ C)
    (fun he _ _ h₀ x => ⟨(h₀ x).1.trans he,(h₀ x).2.trans he⟩)
  suffices ∀ t, ∃ C, ∀ᶠ z : ℕ × ℝ in horizon ×ˢ 𝓝 t, ∀ x,
      |(P.vectors Φ n z.1).h z.2 x| ≤ C ∧ |P.currents Φ n z.1 z.2 x| ≤ C by
    obtain ⟨C,hc',hu⟩ := hb this a b
    exact ⟨C,hc',hu.mono fun _ hz => ⟨fun r hr x => (hz r hr x).1,
      fun r hr x => (hz r hr x).2⟩⟩
  intro t
  obtain ⟨C,_,hx⟩ := h.local_control (tendsto_fst (f := horizon) (g := 𝓝 t)) tendsto_snd
  let M := |electric (translates Φ P.center) t|+1
  have hm := (hp.charges hc.1 h t).abs.eventually_le_const
    (show |electric (translates Φ P.center) t| < M from lt_add_one _)
  refine ⟨max C (7*M*C+28*C),?_⟩
  filter_upwards [hp.law t,hm,hx] with z hz hv hu
  have hs := hu.1.size _ hu.2
  intro x
  have hy := (slice_periodic hε hη hc.1 hn (P.phase z.1+z.2)).range x
  exact ⟨le_max_of_le_left (hs.first x),le_max_of_le_right
    (Vector.transport_le (f := electric (P.Y z.1)) (m₀ := refN n (P.phase z.1)) hs hv
      (hz.range x) hy)⟩

end Family

def Vector.Mild (A : Vector) (ε : ℝ) (E : ℝ → ℝ) (n : ST) :=
  ∀ l : ℝ, OnStrips (Family.refN A.h l) ∧
    Restarts ε (Family.refN A.h l) (Family.refN (A.transport E n n) l)

theorem Batch.mild (B : Batch d) (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hn : FullProfile ε Φ n) (hT : 0 < T) (hp : (B.family T hε hη).Valid ε η Φ) :
    ((B.family T hε hη).linear Φ n).Mild ε (electric (translates Φ B.center))
      (Family.refN n B.center) := by
  let P := B.family T hε hη
  have hs := hp.control hε hη hc hn.classical
  have ha := Family.first_joint hs
  have hb := hp.current_joint hc hn.smooth.continuous hs
  intro l
  refine ⟨⟨(ha.cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).continuousOn,
    ?_⟩,?_⟩
  · intro a b _
    obtain ⟨C,hC,hu⟩ := hp.strip hε hη hc hn.classical (l+a) (l+b)
    refine ⟨C,hC.le,fun t ht x => le_of_tendsto (hs.first (l+t) x).abs ?_⟩
    exact hu.mono fun _ hi => hi.1 _ ⟨add_le_add_right ht.1 l,add_le_add_right ht.2 l⟩ x
  intro s t _ ht x
  obtain ⟨C,_,hu⟩ := hp.strip hε hη hc hn.classical (l+s) (l+s+t)
  have he := Step.pass hε ht ((B.steps hε hη hc hn.classical hT (l+s) ht).and hu) ha hb x
  simpa only [Family.refN,Family.currentLimit,response,add_assoc] using! he

end PastFlow

end Attract

end PeriodicFronts

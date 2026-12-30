module
public import Solutions.SampleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Approximation on expanding windows by a single legal sample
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

variable {i n : ℕ} {U F : ST}

def tol (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
def block (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (-(n:ℝ)) n ×ˢ Icc (tol n - 1) (1 - tol n)

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity
theorem tol_limit : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem block_sub (n : ℕ) : block n ⊆ plane openLevels :=
  fun _ hp => ⟨mem_univ _,by
    rw [openLevels,mem_Ioo]
    constructor <;> linarith only [hp.2.1,hp.2.2,tol_pos n]⟩

theorem exhaust {α : Type*} {l : Filter α} {i : α → ℕ} {v : α → ℝ × ℝ}
    {z : ℝ × ℝ} (hz : z ∈ plane openLevels)
    (hi : Tendsto i l atTop) (hv : Tendsto v l (𝓝 z)) :
    ∀ᶠ a in l, v a ∈ block (i a) := by
  have ht : Tendsto (fun a => (i a : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hi
  have hu := tol_limit.comp hi
  have hx := (continuous_fst.tendsto z).comp hv
  have hy := (continuous_snd.tendsto z).comp hv
  have hb := ht.eventually (eventually_ge_atTop (|z.1|+1))
  have ha := hx.abs.eventually_lt_const (lt_add_one |z.1|)
  have hl := (hu.sub_const 1).eventually_lt hy (by simpa using hz.2.1)
  have hr := hy.eventually_lt (hu.const_sub 1) (by simpa using hz.2.2)
  filter_upwards [ha,hb,hl,hr] with a ha hb hl hr
  exact ⟨abs_le.mp (ha.le.trans hb),hl.le,hr.le⟩

def Close (n : ℕ) (U F : ST) : Prop :=
  ∀ j ∈ Iic n, ∀ z ∈ block n,
    dist (dx j U z.1 z.2) (dx j F z.1 z.2) < tol n

theorem close_ev {F : ℕ → ST} (h : SmoothLimit openLevels F U) (n : ℕ) :
    ∀ᶠ i in atTop, Close n U (F i) := by
  unfold Close
  refine (eventually_all_finite (finite_Iic n)).mpr fun j _ => ?_
  exact Metric.tendstoUniformlyOn_iff.mp
    ((h.jets j).compact (block_sub n) (isCompact_Icc.prod isCompact_Icc)) _ (tol_pos n)

theorem transfer {F H : ℕ → ST} {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) (h : SmoothLimit openLevels F U)
    (hH : ∀ j t, ContDiffOn ℝ ∞ (H j t) openLevels)
    (he : ∀ j, Close (i j) (H j) (F j)) :
    SmoothLimit openLevels H U := by
  refine ⟨hH,h.smooth,fun n z hz => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hu := hi.comp (tendsto_fst (f := atTop) (g := 𝓝 z))
  filter_upwards [exhaust hz hu tendsto_snd,hu.eventually (eventually_ge_atTop n),
    (tol_limit.comp hu).eventually_lt_const (half_pos hδ),
    Metric.tendsto_nhds.mp (h.jets n z hz) _ (half_pos hδ)] with p hp hn hl hd
  exact (dist_triangle _ (dx n (F p.1) p.2.1 p.2.2) _).trans_lt
    ((add_lt_add ((he p.1 n hn p.2 hp).trans hl) hd).trans_eq (add_halves δ))

end Recur

end PeriodicFronts

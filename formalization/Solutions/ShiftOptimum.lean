module
public import Solutions.ShiftPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pressure derivative at the optimized cut, including contact with the cap
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem price_cont (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (f.z sLow) 1) :
    ContinuousOn (fun e => price d f w (P e) (Y e)) S := by
  have hc := W_cont hn hf hw hY hP hy hp
  have hl : ∀ e ∈ S, 0 < (TrialFlow.trial d f w).W (Y e) (P e) :=
    fun _ he => (W_bounds hn hf hw (hp _ he) (hy _ he)).1
  have hm : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1 := fun _ he => ext_level hf (hy _ he)
  exact (line_cont hf hw hP hc hY hp hl hm).add
    (continuousOn_const.add (portion_cont hf hY hc hm hl))

theorem opt_deriv (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    HasDerivAt (fun q => q * optValue d f w q y) (-price d f w p y) p := by
  let W := (TrialFlow.trial d f w).W y
  let F := fun u l => u * cutValue d f w u y l
  let D := fun u l => -cutPrice d f w u y l
  have h₀ := ext_level hf hy
  have hm : MapsTo W (Ioi 0) (admissible d y) := fun _ hu => width_admissible hn hf hw hu hy
  have hc : ContinuousOn W (Ioi 0) :=
    W_cont hn hf hw continuousOn_const continuousOn_id (fun _ _ => hy) (fun _ he => he)
  have hd : ∀ v ∈ Ioi 0, ∀ l ∈ admissible d y, HasDerivAt (fun u => F u l) (D v l) v :=
    fun _ hv _ hl => cut_deriv hf hw hv hl.1.1 h₀
  have hi : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ admissible d y) :=
    (cut_price_cont hf hw hy).neg
  have h₁ := hd p hp _ (hm hp)
  have h₂ := moving_quotient (Ioi_mem_nhds hp) ordConnected_Ioi hd hi hc hm
  have he (v : ℝ) : F v (W v) = v * optValue d f w v y := by
    rw [optValue,opt_outer _ _ _ _ hy.1]
  have hm' {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : F u (W v) ≤ u * optValue d f w u y :=
    mul_le_mul_of_nonneg_left (cut_maximal hn hf hw hu h₀ (hm hv).1) hu.le
  rw [price_eq hn hf hw hp hy]
  refine squeeze_deriv (L := fun u => F u (W p) - F p (W p))
    (U := fun u => F u (W u) - F p (W u)) ?_ ?_ h₂
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with u hu
    rw [he p,he u]
    exact ⟨sub_le_sub (hm' hu hp) le_rfl,sub_le_sub le_rfl (hm' hp hu)⟩
  refine (hasDerivAt_iff_tendsto_slope.mp h₁).congr' (Eventually.of_forall fun x => ?_)
  rw [slope_def_field]

end ShiftMode

end PeriodicFronts

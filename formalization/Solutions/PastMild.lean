module
public import Solutions.PastEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The local heat formula and its invariance under normalized differences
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

def Nice (f : ℝ → ℝ) := Continuous f ∧ ∃ C, ∀ x : ℝ, |f x| ≤ C

structure Step (ε t : ℝ) (n g : ST) : Prop where
  nice : ∀ u ∈ Icc (0:ℝ) t, Nice (n u) ∧ Nice (g u)
  int : ∀ x, IntegrableOn (fun r => sweep (kernelX ε (t-r)) (g r) x) (Ioo 0 t)
  eqn : ∀ x, n t x = sweep (kernel ε t) (n 0) x +
    ∫ r in Ioo 0 t, sweep (kernelX ε (t-r)) (g r) x

def scaled (a : ℝ) (n m : ST) : ST := fun t x => 4*(n t x-m t x)/a

theorem Nice.scaled (hf : Nice f) (hg : Nice g) (a : ℝ) :
    Nice (fun x => 4*(f x-g x)/a) := by
  obtain ⟨hc,C,h₁⟩ := hf
  obtain ⟨hd,D,h₂⟩ := hg
  refine ⟨(continuous_const.mul (hc.sub hd)).div_const _,|(4:ℝ)| * (C+D) / |a|,fun x => ?_⟩
  rw [abs_div,abs_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h₁ x) (h₂ x)))
      (abs_nonneg _)) (abs_nonneg _)

theorem Nice.sweep_scaled {k : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (hk : Integrable k)
    (a x : ℝ) :
    sweep k (fun z => 4*(f z-g z)/a) x = 4*(sweep k f x-sweep k g x)/a := by
  obtain ⟨hc,C,h₁⟩ := hf
  obtain ⟨hd,D,h₂⟩ := hg
  unfold sweep
  simp_rw [show ∀ u v w : ℝ, u * (4*(v-w)/a) = 4*(u*v-u*w)/a by intros; ring]
  rw [integral_div,integral_const_mul,integral_sub (sweep_bdd_int hk hc h₁ x)
    (sweep_bdd_int hk hd h₂ x)]

theorem Step.scaled {p q : ST} (h : Step ε t n p) (h' : Step ε t m₀ q)
    (hε : 0 < ε) (ht : 0 < t) (a : ℝ) :
    Step ε t (scaled a n m₀) (scaled a p q) := by
  have he (x : ℝ) : (fun r => sweep (kernelX ε (t-r)) (PastFlow.scaled a p q r) x)
      =ᵐ[volume.restrict (Ioo 0 t)] fun r => 4*(sweep (kernelX ε (t-r)) (p r) x -
        sweep (kernelX ε (t-r)) (q r) x)/a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (h.nice r (Ioo_subset_Icc_self hr)).2.sweep_scaled
      (h'.nice r (Ioo_subset_Icc_self hr)).2 (heatX_int hε (sub_pos.mpr hr.2)) a _
  refine ⟨fun u hu => ⟨(h.nice _ hu).1.scaled (h'.nice _ hu).1 a,
    (h.nice _ hu).2.scaled (h'.nice _ hu).2 a⟩,fun x =>
      ((((h.int x).sub (h'.int x)).const_mul 4).div_const a).congr (he x).symm,fun x => ?_⟩
  rw [integral_congr_ae (he x),integral_div,integral_const_mul,integral_sub (h.int x) (h'.int x)]
  have hz := left_mem_Icc.mpr ht.le
  unfold PastFlow.scaled
  rw [(h.nice _ hz).1.sweep_scaled (h'.nice _ hz).1 (heat_int hε ht),h.eqn,h'.eqn]
  ring

end PastFlow

end Attract

end PeriodicFronts

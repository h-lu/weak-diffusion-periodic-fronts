module
public import Solutions.EdgeEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform additive position error at every phase and on the whole stretched half-line
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
variable {k M s : ℝ}

def budget (M : ℝ) := 2*M*M+factor M*(M*M)+M*(2*M)+penalty M
def location (M : ℝ) := 2*budget M + M*(2*M)

theorem location_pos (hM : 0 < M) : 0 < location M := by
  have ha := factor_pos M
  have hb := penalty_pos hM
  unfold location budget
  positivity

namespace Profile
variable (p : Profile k M)

theorem H_bound (ht : t ∈ Icc (0:ℝ) p.T) (x : ℝ) : |p.H t x| ≤ M := by
  have hm := p.pos.trans_le p.rate.2
  have hs : p.ε*p.T ≤ 1 := by
    apply le_of_mul_le_mul_left _ (factor_pos M)
    rw [← mul_assoc,mul_one]
    refine p.small.trans ?_
    unfold weight factor
    linarith only [pow_le_pow_left₀ p.lower.le (p.rate.1.trans p.rate.2) 2,sq_nonneg M]
  have hh := slope_bound (f := fun t => p.H t x) (C := p.ε*M)
    (fun t => p.timeH t x) (fun u => by
      rw [abs_mul,abs_neg,abs_of_pos p.viscosity]
      exact mul_le_mul_of_nonneg_left (p.flux_bound u x) p.viscosity.le) 0 t
  rw [p.H_zero,sub_zero,sub_zero,abs_of_nonneg ht.1] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht.2 (mul_nonneg p.viscosity.le hm.le),
    mul_le_mul_of_nonneg_right hs hm.le]

theorem U_bound (ht : t ∈ Icc (0:ℝ) p.T) (x : ℝ) : |p.U t x| ≤ 2*M := by
  have hb : |stretchWeight x| ≤ 1 :=
    (abs_of_pos (B_pos (stretch_mem x))).le.trans (B_le_one _)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (p.posV t x),abs_mul,two_mul]
  exact add_le_add (p.bounds t x).2 ((mul_le_mul hb (p.drift t ht) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul M))

theorem move (ht : t ∈ Icc (0:ℝ) p.T) (x : ℝ) : |p.Q t x-p.Q 0 x| ≤ 2*M := by
  have h : |tanh x*p.D t| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul (abs_tanh_lt_one x).le (p.drift t ht) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul M)
  have hh := p.H_bound ht x
  unfold H at hh
  rw [show p.Q t x-p.Q 0 x = (p.Q t x-tanh x*p.D t-p.Q 0 x)+tanh x*p.D t by ring,
    two_mul]
  exact (abs_add_le _ _).trans (add_le_add hh h)

theorem energy_error (hs : |s| ≤ 1) (ht : t ∈ Icc (0:ℝ) p.T) (x : ℝ) :
    |p.energy s t x - s*(p.c*p.Q 0 x-x)| ≤ budget M := by
  have hm := p.pos.trans_le p.rate.2
  have ha := factor_pos M
  have hb := penalty_pos hm
  have h₁ : |p.U t x*p.R t x| ≤ 2*M*M := by
    rw [abs_mul]
    exact mul_le_mul (p.U_bound ht x) (p.flux_bound t x) (abs_nonneg _) (by positivity)
  have h₂ : |factor M*(p.H t x*p.J t x)| ≤ factor M*(M*M) := by
    rw [abs_mul,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (p.H_bound ht x) (p.fluctuation t x)
      (abs_nonneg _) hm.le) ha.le
  have h₃ : |s*p.c*(p.Q t x-p.Q 0 x)| ≤ M*(2*M) := by
    rw [abs_mul,abs_mul,abs_of_pos p.pos]
    exact mul_le_mul ((mul_le_mul hs p.rate.2 p.pos.le zero_le_one).trans_eq (one_mul M))
      (p.move ht x) (abs_nonneg _) hm.le
  have h₄ : |penalty M*tanh x| ≤ penalty M := by
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_of_le_one_right hb.le (abs_tanh_lt_one x).le
  rw [show p.energy s t x - s*(p.c*p.Q 0 x-x) = p.U t x*p.R t x +
    factor M*(p.H t x*p.J t x) + s*p.c*(p.Q t x-p.Q 0 x) - penalty M*tanh x by
      unfold energy; ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

theorem displacement_side (hs : |s| ≤ 1) (hx : 0 ≤ x) :
    s*(p.c*p.Q 0 x-x) ≤ 2*budget M := by
  have hc (z : ℝ) : Continuous (fun t => p.energy s t z) :=
    (p.energy_cont s).comp (continuous_id'.prodMk continuous_const)
  have hb : s*(p.c*p.Q 0 x-x) - budget M ≤ budget M := by
    apply period_sandwich p.duration (hc x) (hc 0) (p.energy_period hs hx)
    · intro u hu
      linarith only [(abs_le.mp (p.energy_error hs hu x)).1]
    intro u hu
    have h := (abs_le.mp (p.energy_error hs hu 0)).2
    simpa only [p.zero,mul_zero,sub_zero] using h
  linarith only [hb]

theorem position (t : ℝ) (hx : 0 ≤ x) : |p.c*p.Q t x-x| ≤ location M := by
  have h₀ : |p.c*p.Q 0 x-x| ≤ 2*budget M := by
    apply abs_le.mpr
    constructor
    · linarith only [p.displacement_side (s := -1) (by norm_num) hx]
    linarith only [p.displacement_side (s := 1) (by norm_num) hx]
  obtain ⟨u,hu,he⟩ := p.periodic.exists_mem_Ico p.duration t 0
  rw [zero_add] at hu
  rw [he,show p.c*p.Q u x-x = p.c*p.Q 0 x-x + p.c*(p.Q u x-p.Q 0 x) by ring]
  refine (abs_add_le _ _).trans (add_le_add h₀ ?_)
  rw [abs_mul,abs_of_pos p.pos]
  exact mul_le_mul p.rate.2 (p.move ⟨hu.1,hu.2.le⟩ x) (abs_nonneg _)
    (p.pos.trans_le p.rate.2).le

theorem location_error (t : ℝ) (hx : 0 ≤ x) :
    |p.Q t x-x/p.c| ≤ location M/k := by
  rw [← mul_div_cancel_left₀ (p.Q t x) p.pos.ne',← sub_div,abs_div,abs_of_pos p.pos]
  exact div_le_div₀ (location_pos (p.pos.trans_le p.rate.2)).le (p.position t hx)
    p.lower p.rate.1

end Profile
end Edge
end PeriodicFronts

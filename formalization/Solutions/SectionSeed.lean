module
public import Solutions.SectionRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An explicit initial point of the section with algebraic tails
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {k M C ρ : ℝ}

theorem arc_limit : Tendsto arcWeight (𝓝[<] 1) (𝓝 0) := by
  simpa only [show arcWeight 1 = 0 by norm_num [arcWeight,B]] using
    (arcWeight_cont.continuousWithinAt (x := 1) (s := Iio 1)).tendsto

theorem arc_inverse (hk : 0 < k) :
    InverseFront (fun y => k*y/arcWeight y) (fun y => k/(arcWeight y)^3) := by
  have hl : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have ht := hl.const_mul k
  rw [mul_one] at ht
  constructor
  · intro y hy
    exact ((arcWeight_second hy).const_mul (-k)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun i => by ring)
  · exact fun _ hy => continuousAt_const.div (arcWeight_cont.continuousAt.pow 3)
      (pow_ne_zero _ (arcWeight_pos hy).ne')
  · exact fun _ hy => div_pos hk (pow_pos (arcWeight_pos hy) _)
  · intro x hx y hy hxy
    apply div_le_div_of_nonneg_left hk.le (pow_pos (arcWeight_pos (levels_open hy)) 3)
    have ha : arcWeight y ≤ arcWeight x :=
      Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1 hxy 2) 1)
    exact pow_le_pow_left₀ (arcWeight_pos (levels_open hy)).le ha _
  · intro y _
    simp [arcWeight,B,neg_div]
  · apply tendsto_atTop.mpr
    intro a
    have h := arc_limit.const_mul a
    rw [mul_zero] at h
    filter_upwards [he,h.eventually_lt ht hk] with y hy hy'
    exact (le_div_iff₀ (arcWeight_pos (levels_open (Ioo_subset_Ico_self hy)))).mpr hy'.le
  · have h := (ht.mul arc_limit).div (hl.const_add 1) (by norm_num)
    rw [mul_zero,zero_div] at h
    apply h.congr'
    filter_upwards [he] with y hy
    have ha := arcWeight_pos (levels_open (Ioo_subset_Ico_self hy))
    have hb : (arcWeight y)^2 = 1-y^2 := arcWeight_sq (levels_open (Ioo_subset_Ico_self hy))
    have h₁ : 0 < 1+y := by linarith only [hy.1]
    simp only [Pi.div_apply]
    field_simp
    linear_combination y * hb

theorem arc_sensor {w z : ℝ} (hk : 0 < k) (hw : 0 < w) (hz : z ∈ levels)
    (hk' : k^2 = w^2+2*w*|d|) (hs : k*z/arcWeight z = |d|) :
    2*k*arcWeight z - 2*(1-z)*|d| = 2*w := by
  let a := k / arcWeight z
  have hp := arcWeight_pos (levels_open hz)
  have ha : 0 < a := div_pos hk hp
  have h₁ : k = a * arcWeight z := (div_mul_cancel₀ _ hp.ne').symm
  have h₂ : |d| = a*z := by rw [← hs]; unfold a; ring
  have h₃ : k^2 + |d|^2 = a^2 := by
    rw [h₁,h₂,mul_pow,mul_pow,arcWeight_sq (levels_open hz),B]
    ring
  have h₄ : a = w+|d| := by
    have he : a^2 = (w+|d|)^2 := by linarith only [h₃,hk']
    exact (sq_eq_sq₀ ha.le (by positivity)).mp he
  have he : k*arcWeight z+z*|d| = a := by
    rw [h₁,h₂]
    have hb : (arcWeight z)^2 = 1-z^2 := arcWeight_sq (levels_open hz)
    linear_combination a*hb
  linarith only [he,h₄]


theorem section_seed (hs : floorS d < sHigh) :
    ∃ k : ℝ, 0 < k ∧ ∀ C : ℝ, 2*k ≤ C → ∀ ρ : ℝ, 0 ≤ ρ →
      ∀ M : ℝ, 0 < M → 1 ≤ 2*M*k → (leftSection d M C ρ).Nonempty := by
  let w := (sHigh-floorS d)/2
  let k := √(w^2+2*w*|d|)
  have hw : 0 < w := half_pos (sub_pos.mpr hs)
  have hk : 0 < k := by unfold k; positivity
  have hk' : k^2 = w^2+2*w*|d| := Real.sq_sqrt (by positivity)
  have hl := arc_limit.const_mul (2*k)
  rw [mul_zero] at hl
  obtain ⟨p,hp,hE,hQ,hV,hP⟩ := (arc_inverse hk).realize
    (fun y hy => ((arcWeight_deriv (levels_open hy)).const_mul (2*k)).congr_deriv
      (by ring)) hl d jMinus
  have hz := hp.z_mem
  have hq := hQ _ (levels_open hz)
  rw [frontZ,hp.Q_level] at hq
  have ho := hp.sensor_eq
  rw [hP _ hz,arc_sensor hk hw hz hk' hq.symm] at ho
  refine ⟨k,hk,fun C hc ρ hρ M hM hm => ⟨p,
    show SectionData M C ρ p from ⟨hp,hE,?_,?_,?_⟩⟩⟩
  · unfold w at ho
    constructor <;> linarith only [ho,hρ]
  · rw [hV _ (levels_open zero_level),show arcWeight 0 = 1 by norm_num [arcWeight,B],
      one_pow,div_one,div_le_iff₀ (by positivity),mul_comm]
    exact hm
  intro y hy
  rw [hP _ hy]
  exact (sub_le_self _ (mul_nonneg (hp.tail_nn 0) (B_pos (levels_open hy)).le)).trans
    (mul_le_mul_of_nonneg_right hc (arcWeight_pos (levels_open hy)).le)

end PeriodicFronts


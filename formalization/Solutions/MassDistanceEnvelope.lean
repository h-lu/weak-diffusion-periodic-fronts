module
public import Solutions.MassDistancePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integral tests with independently ordered pressure and spatial arguments
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem envelope (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) (hp : 0 < p) :
    let s := p*Sweep.reach f
    defect f w p y - defect f w p x ∈
      Icc (below s y - below s x) (above s y - above s x) := by
  have hi := (density_int hf hw hy hp).mono_set (Ico_subset_Ico_left hx.1)
  have he (t : ℝ) (ht : t ∈ Ico x y) :=
    density_range hf hw (short hy ⟨hx.1.trans ht.1,ht.2⟩) hp
  dsimp only
  rw [← delta hf hw hx hy hxy hp]
  constructor
  · unfold below
    rw [← polynomial_total hxy]
    apply setIntegral_mono_on (polynomial_int _ _ _ _ _ _) hi measurableSet_Ico
    intro t ht
    rw [below_eq]
    exact (he _ ht).1
  unfold above
  rw [← polynomial_total hxy]
  apply setIntegral_mono_on hi (polynomial_int _ _ _ _ _ _) measurableSet_Ico
  intro t ht
  rw [above_eq]
  exact (he _ ht).2

theorem whole (hz : z ∈ levels) (hp : 0 < p) :
    defect f w p z ∈ Icc (below (p*Sweep.reach f) z) (above (p*Sweep.reach f) z) := by
  have he := envelope hf hw zero_level hz hz.1 hp
  have h₁ : defect f w p 0 = 0 := by
    rw [← total hf hw zero_level hp]
    simp
  dsimp only at he
  rwa [h₁,sub_zero,below_zero,sub_zero,above_zero,sub_zero] at he

theorem compare_below (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y)
    (hs : 0 < s) (h : s ≤ p*Sweep.reach f) :
    below s x ≤ defect f w p y := by
  have hd := Sweep.reach_pos hf
  have hi := (whole hf hw hx (div_pos hs hd)).1
  rw [div_mul_cancel₀ _ hd.ne'] at hi
  exact hi.trans (monotone hf hw hx hy hxy (div_pos hs hd) ((div_le_iff₀ hd).mpr h))

theorem compare_above (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y)
    (hp : 0 < p) (h : p*Sweep.reach f ≤ s) :
    defect f w p x ≤ above s y := by
  have hd := Sweep.reach_pos hf
  have hs := (mul_pos hp hd).trans_le h
  have hi := (whole hf hw hy (div_pos hs hd)).2
  rw [div_mul_cancel₀ _ hd.ne'] at hi
  exact (monotone hf hw hx hy hxy hp ((le_div_iff₀ hd).mpr h)).trans hi

theorem remainder (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) (hp : 0 < p) :
    defect f w p y ≤ distance x + (y-x)*(p*tariff f) := by
  have hi := (density_int hf hw hy hp).mono_set (Ico_subset_Ico_left hx.1)
  have hj : IntegrableOn (fun _ => p*tariff f) (Ico x y) :=
    integrableOn_const measure_Ico_lt_top.ne
  have he := setIntegral_mono_on hi hj measurableSet_Ico (fun _ ht =>
    (density_mem hf hw (short hy ⟨hx.1.trans ht.1,ht.2⟩) hp).2)
  rw [delta hf hw hx hy hxy hp,setIntegral_const,volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hxy),smul_eq_mul] at he
  have hu := (content_inc hf hw hp).monotoneOn (levels_open zero_level) (levels_open hx) hx.1
  rw [content_pos_side _ _ _ le_rfl] at hu
  simp only [Ico_self,Measure.restrict_empty,integral_zero_measure] at hu
  change defect f w p y - (distance x - p*content f w p x) ≤ _ at he
  linarith only [he,mul_nonneg hp.le hu]

end MassDistance

end PeriodicFronts

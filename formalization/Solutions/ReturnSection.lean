module
public import Solutions.FrontCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Convex coordinates for an auxiliary section of physical data
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {M C ρ : ℝ}

def CostWall (p : D d) (C : ℝ) :=
  ∀ y ∈ levels, frontCost p y - frontR p * B y ≤ C * arcWeight y

structure SectionData (M C ρ : ℝ) (p : D d) : Prop where
  front : Front p
  electric : field p = jMinus
  sensor : observe p ∈ Icc (sHigh-ρ) (sHigh+ρ)
  cap : 1/(2*M) ≤ frontV p 0
  wall : CostWall p C

def leftSection (d M C ρ : ℝ) : Set (D d) := {p | SectionData M C ρ p}

def sectionCoord (p : D d) : Option (↥openLevels ⊕ ↥levels) → ℝ
  | none => observe p
  | some (.inl y) => frontQ p y - frontR p * y
  | some (.inr y) => frontCost p y - frontR p * B y

theorem section_convex (hs : floorS d < sHigh-ρ) :
    Convex ℝ (sectionCoord '' leftSection d M C ρ) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb hab
  change SectionData M C ρ p at hp
  change SectionData M C ρ q at hq
  have ht : a*observe p+b*observe q ∈ Icc (sHigh-ρ) (sHigh+ρ) :=
    convex_Icc _ _ hp.sensor hq.sensor ha hb hab
  obtain ⟨r,c,hc,hr,hE,ho,hQ,hV,hP⟩ :=
    front_combination hp.front hq.front ha hb hab (hs.trans_le ht.1) jMinus
  have hR := hP 0 ⟨le_rfl,zero_lt_one⟩
  rw [hr.cost_zero,hp.front.cost_zero,hq.front.cost_zero,show B 0 = 1 by norm_num [B],
    mul_one] at hR
  refine ⟨r,show SectionData M C ρ r from ⟨hr,hE,ho.symm ▸ ht,?_,?_⟩,?_⟩
  · rw [hV _ (by constructor <;> norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hp.cap ha,mul_le_mul_of_nonneg_left hq.cap hb,hc,
      congrArg (fun x => x*(1/(2*M))) hab]
  · intro y hy
    rw [hP _ hy,hR]
    linarith only [mul_le_mul_of_nonneg_left (hp.wall _ hy) ha,
      mul_le_mul_of_nonneg_left (hq.wall _ hy) hb,
      congrArg (fun x => x*(C*arcWeight y)) hab]
  · funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases i with _|⟨y|y⟩
    · exact ho
    · simp only [sectionCoord,hQ _ y.property,hR]
      ring
    · simp only [sectionCoord,hP _ y.property,hR]
      ring

theorem Front.cap_iff (hp : Front p) (hM : 0 < M) :
    1/(2*M) ≤ frontV p 0 ↔ deriv (frontN p) d ≤ M := by
  rw [frontV,hp.Q_zero,add_zero,div_le_div_iff₀ (by positivity)
    (mul_pos (by norm_num) (hp.pos d))]
  constructor <;> intro h <;> linarith

theorem SectionData.lip (hp : SectionData M C ρ p) (hM : 0 < M) (x y : ℝ) :
    |frontN p x - frontN p y| ≤ M * |x-y| :=
  (hp.front.lip y x).trans (mul_le_mul_of_nonneg_right
    ((hp.front.cap_iff hM).mp hp.cap) (abs_nonneg _))

theorem Front.cost_bound {H : ℝ} (hp : Front p) (hw : CostWall p C)
    (hr : frontR p ≤ H) (hy : y ∈ levels) :
    frontCost p y ≤ (H+C) * arcWeight y := by
  have hb := arcWeight_sq (levels_open hy)
  have hz := arcWeight_pos (levels_open hy)
  have hw' : B y ≤ arcWeight y := by nlinarith only [hb,hz,arcWeight_le y]
  have hn : 0 ≤ frontR p := hp.tail_nn 0
  linarith only [hw _ hy,mul_le_mul_of_nonneg_left hw' hn,
    mul_le_mul_of_nonneg_right hr hz.le]

end PeriodicFronts


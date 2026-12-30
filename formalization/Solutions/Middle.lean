module
public import Solutions.DriftGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Complete middle sets collapse in an independent positive rectangle
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C δ : ℝ}

def excludesGap (ε η C : ℝ) :=
  ∀ D : ℝ, 0 < D → ∃ σ T : ℝ, FutureWindow ε η C D (σ*D) T ∧
      2*ε + 4*C^2*spreadCost C*σ < 1/C^3

theorem excludes_small (hc : 0 < C) : Small fun ε η => excludesGap ε η C := by
  have hg := spreadCost_pos hc
  obtain ⟨σ,hσ,hσ'⟩ := exists_between
    (lt_min one_pos (show 0 < (1/C^3)/(4*C^2*spreadCost C) by positivity))
  obtain ⟨hσ₁,hσ₂⟩ := lt_min_iff.mp hσ'
  have hh := (lt_div_iff₀' (show 0 < 4*C^2*spreadCost C by positivity)).mp hσ₂
  let T := 2/σ
  have ht : 0 < T := by unfold T; positivity
  have ht' : σ*T = 2 := mul_div_cancel₀ _ hσ.ne'
  have h₁ := ((((visc_zero.const_mul 5).mul_const (C^2)).mul_const T).eventually_lt_const
    (show 5*0*C^2*T < σ by simpa using hσ))
  have h₂ := (relax_zero.const_mul 20).eventually_lt_const (show 20*0 < σ by simpa using hσ)
  have h₃ := ((visc_zero.const_mul 2).add_const (4*C^2*spreadCost C*σ)).eventually_lt_const
    (show 2*0 + 4*C^2*spreadCost C*σ < 1/C^3 by simpa using hh)
  apply small_iff.mpr
  filter_upwards [h₁,h₂,h₃] with z hz₁ hz₂ hz₃
  intro D hD
  refine ⟨σ,T,⟨⟨by positivity,mul_le_of_le_one_left hD.le hσ₁.le⟩,ht,?_,?_,
    mul_le_mul_of_nonneg_right hz₂.le hD.le⟩,hz₃⟩
  · linarith only [hD,congrArg (· * D) ht']
  linarith only [mul_le_mul_of_nonneg_right hz₁.le hD.le]

theorem Invariant.single_drift (h : Invariant ε η K) (hne : K.Nonempty)
    (ha : ∀ p ∈ K, scaledDrift ε p = a) :
    ∃ q ∈ equilibria d ε η, K = {q} := by
  obtain ⟨p,hp⟩ := hne
  have h₀ : ∀ q ∈ K, scaledDrift ε q ∈ Icc a a :=
    fun q hq => ⟨(ha q hq).ge,(ha q hq).le⟩
  have hi := (h.pressure_bounds h₀ hp (levels_open zero_level)).2
  rw [show B 0 = 1 by norm_num [B],mul_one] at hi
  have ha' := (h.stateP_pos hp (levels_open zero_level)).trans_le hi
  have hε := h.visc
  apply h.constant_negative (x := 2*ε*a/7) (by positivity) _ ⟨_,hp⟩
  intro q hq
  have hh := ha _ hq
  rw [scaledDrift,F,div_eq_iff (mul_pos (by norm_num) hε).ne'] at hh
  linarith only [hh]

theorem Invariant.middle (h : Invariant ε η K) (hne : K.Nonempty)
    (hS : floorS d < sZero) (hm : Middle K δ) (hδ : δ ≤ middleTol d)
    (hη : η ≤ 1/100) (he : excludesGap ε η (middleConst d)) :
    ∃ q ∈ equilibria d ε η, K = {q} := by
  obtain ⟨p,hp,hmin⟩ := h.compact.exists_isMinOn hne (scaledDrift_cont d ε).continuousOn
  obtain ⟨q,hq,hmax⟩ := h.compact.exists_isMaxOn hne (scaledDrift_cont d ε).continuousOn
  have h₀ : scaledDrift ε p ≤ scaledDrift ε q := hmin hq
  rcases h₀.eq_or_lt with hab|hab
  · exact h.single_drift hne (a := scaledDrift ε q) (fun z hz =>
      le_antisymm (hmax hz) (hab.ge.trans (hmin hz)))
  have hr : MiddleRange ε η K (scaledDrift ε p) (scaledDrift ε q) :=
    ⟨h,fun z hz => le_trans (le_add_of_nonneg_right (abs_nonneg _))
      ((hm z hz).trans (hδ.trans ((min_le_left _ _).trans
        (by norm_num [centreTol])))),fun _ hz => ⟨hmin hz,hmax hz⟩,hη⟩
  have hb := hr.box hS hm hδ hab ⟨_,hp,rfl⟩ ⟨_,hq,rfl⟩
  obtain ⟨σ,T,hw,hl⟩ := he _ hb.width
  exact False.elim (hl.not_ge (hb.gap_necessary hq hp rfl rfl hw))

theorem middle_small (hS : floorS d < sZero) :
    Small fun ε η => ∀ U : Evolution d, Dynamics ε η U → ∀ q : D d,
      ∀ δ : ℝ, δ ≤ middleTol d → Middle (omega U q) δ → Settled ε η U q := by
  apply small_iff.mpr
  filter_upwards [positive_params,relax_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/100),
    (excludes_small (one_pos.trans_le (middleConst_large d))).ev] with z hz hη he
  intro U h q δ hδ hm
  exact (h.invariant hz.1 hz.2 q).middle (h.2 q).2.2.1.nonempty hS hm hδ hη.le he

theorem middle_goal : MiddleGoal := by
  intro d hS u v δ huv hδ U q hm
  filter_upwards [(middle_small hS).along huv,hδ.eventually_lt_const (middleTol_pos hS)]
    with i hi hi'
  exact hi _ (hm i).1 _ _ hi'.le (hm i).2

end PeriodicFronts


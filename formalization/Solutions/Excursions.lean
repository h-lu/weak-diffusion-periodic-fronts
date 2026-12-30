module
public import Solutions.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Scalar bounds on the whole forward half-line

A large observation forces the field negative. Split each excursion at a
fixed time after its start and apply the two primitive estimates.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η M K a b t : ℝ} {Y : ℝ → D d} {f : ℝ → ℝ}

theorem last_below (hc : ContinuousOn f (Ici 0)) (h : f 0 ≤ M) (ht : 0 ≤ t) :
    ∃ a ∈ Icc 0 t, f a ≤ M ∧ ∀ r ∈ Ioc a t, M < f r := by
  let S := Icc 0 t ∩ f ⁻¹' Iic M
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨a,⟨ha,hf⟩,hm⟩ := hs.exists_isGreatest ⟨0,left_mem_Icc.mpr ht,h⟩
  refine ⟨a,ha,hf,fun r hr => lt_of_not_ge fun h' => ?_⟩
  exact hr.1.not_ge (hm (show r ∈ S from ⟨⟨ha.1.trans hr.1.le,hr.2⟩,h'⟩))

theorem observation_nonneg (q : D d) : 0 ≤ observe q :=
  le_trans (by unfold floorS; have := le_max_right (-d) (0:ℝ); positivity) (observation_floor q)

theorem FollowsField.upper (h : FollowsField η Y) (hc : ContinuousOn Y (Ici 0))
    (hη : 0 < η) (hM : 2 ≤ M) (hm : field (Y 0) ≤ M) (ht : 0 ≤ t) : field (Y t) ≤ M := by
  have he := (continuous_field d).comp_continuousOn hc
  obtain ⟨s,hs,hg⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (he.mono Icc_subset_Ici_self)
  refine le_trans (hg (right_mem_Icc.mpr ht)) ?_
  by_contra! hn
  have hs' : 0 < s := hs.1.lt_of_ne (by rintro rfl; exact hn.not_ge hm)
  have hh := deriv_left_sign hs' (h s hs').hasDerivWithinAt
    (fun _ hr => hg (Icc_subset_Icc_right hs.2 hr))
  refine hh.not_gt (div_neg_of_neg_of_pos ?_ hη)
  exact mul_neg_of_pos_of_neg (by norm_num [beta]) (sub_neg.mpr
    ((cubic_outer (hM.trans hn.le)).1.trans_le
      ((neg_nonpos.mpr (sq_nonneg _)).trans (observation_nonneg _))))

theorem FollowsField.lower (h : FollowsField η Y) (hc : ContinuousOn Y (Ici 0))
    (hη : 0 < η) (hM : 2 ≤ M) (hm : -M ≤ field (Y 0))
    (hb : ∀ r ∈ Ici (0:ℝ), observe (Y r) ≤ M) (ht : 0 ≤ t) : -M ≤ field (Y t) := by
  have he := (continuous_field d).comp_continuousOn hc
  obtain ⟨s,hs,hg⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (he.mono Icc_subset_Ici_self)
  refine le_trans ?_ (hg (right_mem_Icc.mpr ht))
  by_contra! hn
  have hs' : 0 < s := hs.1.lt_of_ne (by rintro rfl; exact hn.not_ge hm)
  have hh := deriv_left_sign hs' (h s hs').neg.hasDerivWithinAt
    (fun _ hr => neg_le_neg (hg (Icc_subset_Icc_right hs.2 hr)))
  refine hh.not_gt (neg_neg_of_pos (div_pos ?_ hη))
  change field (Y s) < -M at hn
  have h₂ : 2 ≤ -field (Y s) := by linarith
  have hw := (cubic_outer h₂).2
  rw [neg_neg] at hw
  exact mul_pos (by norm_num [beta]) (sub_pos.mpr
    ((hb s hs.1).trans_lt ((show M < (-field (Y s))^2 by nlinarith).trans hw)))

theorem cubic_excursion {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ M) :
    R x < 20 + 3*M := by
  have hh := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.monotone
    (show (-1:ℝ) ≤ x+3/50 by linarith)
  unfold R
  linarith

/-- Once a high-observation interval has lasted long enough, the field
remains at or below −1 up to the end of that interval. -/
theorem FollowsField.force_negative (h : FollowsField η Y) (hc : ContinuousOn Y (Ici 0))
    (hη : 0 < η) (ha : 0 ≤ a) (ht : a < t)
    (hm : ∀ r ∈ Icc a t, field (Y r) ≤ M)
    (ho : ∀ r ∈ Ioc a t, 21 + 3*M < observe (Y r))
    (hd : a + 5*η*(M+1) ≤ t) : field (Y t) ≤ -1 := by
  by_contra! hh
  let f := fun r => η * field (Y r) + (1/5)*(r-a)
  have hi : ContinuousOn f (Icc a t) := (continuousOn_const.mul
    ((continuous_field d).comp_continuousOn (hc.mono (show Icc a t ⊆ Ici 0 from fun _ hr => ha.trans hr.1)))).add
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨s,hs,hg⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hi
  have he : f t ≤ f s := hg (right_mem_Icc.mpr ht.le)
  have hs' : a < s := by
    refine hs.1.lt_of_ne fun e => ?_
    rw [← e] at he
    unfold f at he
    linarith only [he,hd,mul_lt_mul_of_pos_left hh hη,
      mul_le_mul_of_nonneg_left (hm a (left_mem_Icc.mpr ht.le)) hη.le]
  have hue : -1 ≤ field (Y s) := by
    by_contra! hl
    unfold f at he
    linarith only [he,mul_lt_mul_of_pos_left (hl.trans hh) hη,hs.2]
  have hR := cubic_excursion hue (hm s hs)
  have hO := ho s ⟨hs',hs.2⟩
  have hf : HasDerivAt f (feedback (Y s) + 1/5) s := by
    have hf := ((h s (ha.trans_lt hs')).const_mul η).fun_add
      (((hasDerivAt_id' s).sub_const a).const_mul (1/5))
    exact hf.congr_deriv (by rw [mul_div_cancel₀ _ hη.ne', mul_one])
  have hk := deriv_left_sign hs' hf.hasDerivWithinAt
    (fun _ hr => hg (Icc_subset_Icc_right hs.2 hr))
  unfold feedback beta at hk
  linarith only [hk,hR,hO]

theorem FollowsField.global_observation (h : FollowsField η Y)
    (hp : Prescribed ε (fun t => field (Y t)) Y) (hε : 0 < ε) (hη : 0 < η) :
    ∃ P : ℝ, 0 < P ∧ ∀ t ∈ Ici (0:ℝ), observe (Y t) ≤ P := by
  let M := max 2 (field (Y 0))
  let H := max (21 + 3*M) (observe (Y 0))
  let D₀ := 5*η*(M+1)
  let B₀ := H + (7*M)*D₀ + (4*log 2+1)*√(ε*D₀)
  have hM : 2 ≤ M := le_max_left _ _
  have hM' : 0 < M := by linarith
  have hd : 0 < D₀ := by unfold D₀; positivity
  have hh : 21 + 3*M ≤ H := le_max_left _ _
  have hH : 0 < H := by linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hB : 0 < B₀ := by unfold B₀; positivity
  have hf := fun t (ht : 0 ≤ t) => h.upper hp.1 hη hM (le_max_right _ _) ht
  have hu := hp.hasProfile hε
  have hr := hp.regular hε
  refine ⟨B₀ + 4*ε*log 2/7,by positivity,fun t ht => ?_⟩
  obtain ⟨a,ha,h₀,h₁⟩ := last_below ((continuous_observe d).comp_continuousOn hp.1)
    (show observe (Y 0) ≤ H from le_max_right _ _) ht
  have hi : ∀ r ∈ Icc a (a+D₀), observe (Y r) ≤ B₀ := by
    intro r hr'
    change observe (Y a) ≤ H at h₀
    rcases hr'.1.eq_or_lt with e|e
    · rw [← e]
      exact h₀.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ (7*M)*D₀)).trans
        (le_add_of_nonneg_right (by positivity)))
    have hj := hu.observe_upper hr hε ha.1 e (7*M) (by positivity)
      (fun s hs => mul_le_mul_of_nonneg_left (hf s (ha.1.trans hs.1)) (by norm_num))
    have h₂ : r-a ≤ D₀ := by linarith [hr'.2]
    have h₃ : √(ε*(r-a)) ≤ √(ε*D₀) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₂ hε.le)
    unfold B₀
    linarith only [h₀,hj,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 7*M by positivity),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4*log 2+1 by positivity)]
  rcases le_or_gt t (a+D₀) with e|e
  · exact (hi t ⟨ha.2,e⟩).trans (le_add_of_nonneg_right (by positivity))
  have he : ∀ r ∈ Icc (a+D₀) t, coeff Y r ≤ -7 := by
    intro r hr'
    have hr₀ : a < r := (lt_add_of_pos_right _ hd).trans_le hr'.1
    have hg := h.force_negative hp.1 hη ha.1 hr₀
      (fun s hs => hf s (ha.1.trans hs.1))
      (fun s hs => hh.trans_lt (h₁ s ⟨hs.1,hs.2.trans hr'.2⟩)) hr'.1
    unfold coeff F
    linarith only [hg]
  have h₂ := hu.observe_negative hr hε (add_nonneg ha.1 hd.le) e
    (by norm_num : (0:ℝ) < 7) he
  linarith only [h₂,hi (a+D₀) (right_mem_Icc.mpr (le_add_of_nonneg_right hd.le))]

theorem FollowsField.global_bound (h : FollowsField η Y)
    (hp : Prescribed ε (fun t => field (Y t)) Y) (hε : 0 < ε) (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M ∧ observe (Y t) ≤ M := by
  obtain ⟨P,hP,hp'⟩ := h.global_observation hp hε hη
  let M := 2 + |field (Y 0)| + P
  have hM : 2 ≤ M := by unfold M; linarith [abs_nonneg (field (Y 0))]
  have hm : |field (Y 0)| ≤ M := by unfold M; linarith
  have ho : ∀ t ∈ Ici (0:ℝ), observe (Y t) ≤ M :=
    fun _ ht => (hp' _ ht).trans (le_add_of_nonneg_left (by positivity))
  exact ⟨M,by linarith, fun t ht => ⟨abs_le.mpr ⟨h.lower hp.1 hη hM (abs_le.mp hm).1 ho ht,
    h.upper hp.1 hη hM (abs_le.mp hm).2 ht⟩,ho t ht⟩⟩

theorem evolveD_bounded (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ici (0:ℝ), |field (evolveD hε hη q t)| ≤ M ∧
      observe (evolveD hε hη q t) ≤ M :=
  FollowsField.global_bound (fun _ ht => evolveD_field_deriv hε hη q ht)
    (evolveD_mild hε hη q).prescribed hε hη

end PeriodicFronts

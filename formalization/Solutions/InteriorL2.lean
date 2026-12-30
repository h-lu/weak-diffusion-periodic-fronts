module
public import Solutions.GapIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Global L² estimates on positive strips

Restarting halfway through a short time interval gives bounds independent
of the difference spacing. The first derivative of the free heat part
uses the relative L² norm and the derivative of the reference. The second
step uses only the first differences of the density.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η s t τ a b h M K A B H : ℝ} {n : ℕ} {f g k : ℝ → ℝ}

theorem evolveN_abs (hε : 0 < ε) (hη : 0 < η) (q : D d) (hs : 0 < s) (x : ℝ) :
    |evolveN hε hη q s x| ≤ 1 := by
  have hu := evolveN_range hε hη q hs x
  exact (abs_of_nonneg hu.1).le.trans hu.2

theorem amplitude_le_of_norm (hε : 0 < ε) (hη : 0 < η) {q : D d}
    (hm : ‖(evolveD hε hη q s).val‖ ≤ M) :
    |amplitude hε hη q s| ≤ 7*M := by
  rw [amplitude,F,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 7)]
  exact mul_le_mul_of_nonneg_left ((ambient_snd_le _).trans hm) (by norm_num)

theorem sweep_sub (hk : Integrable k) (hf : Continuous f) (hg : Continuous g)
    (hA : ∀ z, |f z| ≤ A) (hB : ∀ z, |g z| ≤ B) :
    sweep k (fun x => f x - g x) = fun x => sweep k f x - sweep k g x := by
  funext x
  simp only [sweep,mul_sub,integral_sub (sweep_bdd_int hk hf hA x) (sweep_bdd_int hk hg hB x)]

theorem initial_heat_one (hε : 0 < ε) (hη : 0 < η) {q : D d} (hs : 0 < s) (ht : 0 < t)
    (hm : ‖(evolveD hε hη q s).val‖ ≤ M) (hh : 0 < h) :
    Bound₂ (diffN h 1 (sweep (kernel ε t) (density (evolveD hε hη q s))))
      ((heatCost ε * √(M+‖refExcess‖) / √t + size₂ refD)*h) := by
  have hf := (evolveN_strips hε hη q).space hs
  have hb := evolveN_abs hε hη q hs
  have ha := evolveN_ae hε hη q hs
  have h₀ : Bound₂ (fun x => evolveN hε hη q s x - ref x) (√(M+‖refExcess‖)) :=
    (density_ref₂ hm).congr (ha.symm.sub (EventuallyEq.refl _ _))
  have h₁ := h₀.heatX (hf.sub ref_cont).measurable hε ht
  rw [sweep_sub (heatX_int hε ht) hf ref_cont hb ref_abs,
    heat_deriv_comm hε ht hasDeriv_ref refD_cont ref_abs refD_abs,div_mul_eq_mul_div] at h₁
  have h₂ := Bound₂.heat ⟨refD_mem, le_rfl⟩ refD_cont.measurable hε ht
  rw [← sweep_congr (EventuallyEq.refl _ _) ha]
  exact inc_of_deriv hh (heat_deriv hε ht hf hb)
    (sweep_bdd_cont (heatX_int hε ht) hf hb)
    ((h₁.add h₂).congr (Eventually.of_forall fun _ => sub_add_cancel _ _))

theorem initial_heat_two (hε : 0 < ε) (hη : 0 < η) {q : D d} (hs : 0 < s) (ht : 0 < t)
    (hh : 0 < h) (hk : diffSize h 1 (evolveD hε hη q s) ≤ K*h) :
    Bound₂ (diffN h 2 (sweep (kernel ε t) (density (evolveD hε hη q s))))
      ((heatCost ε * K / √t + 0)*h^2) := by
  have hf := (evolveN_strips hε hη q).space hs
  have hb := evolveN_abs hε hη q hs
  have ha := evolveN_ae hε hη q hs
  have hi : Bound₂ (inc h (evolveN hε hη q s)) (K*h) :=
    ((diffSize_bound hh (.inl rfl) _).weaken hk).congr (inc_congr ha.symm h)
  have hc : Continuous (inc h (evolveN hε hη q s)) :=
    (hf.comp (continuous_id'.add continuous_const)).sub hf
  have hd : ∀ z, |inc h (evolveN hε hη q s) z| ≤ 1+1 := fun z =>
    (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have he := inc_of_deriv hh (heat_deriv hε ht hc hd)
    (sweep_bdd_cont (heatX_int hε ht) hc hd) (hi.heatX hc.measurable hε ht)
  rw [← sweep_congr (EventuallyEq.refl _ _) ha, diffN_two,
    inc_sweep (heat_int hε ht) hf.measurable (Eventually.of_forall hb)]
  convert he using 1
  ring

def interiorL2Cost (A B τ : ℝ) := 2*(2*A*√τ+τ*B)/τ

theorem interiorL2Cost_nn (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 < τ) :
    0 ≤ interiorL2Cost A B τ := by unfold interiorL2Cost; positivity

theorem interiorL2_half {r : ℝ} (hr : 0 < r) (hrt : r ≤ τ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hK : 0 ≤ K) (hc : nonlinearCost ε M (r/2) ≤ 1/4) :
    r * ((A / √(r/2) + B)*H + nonlinearCost ε M (r/2) * (K / (r/2))) ≤
      (2*A*√τ+τ*B)*H + K/2 := by
  have hl : r * (A / √(r/2)) = 2*A*√(r/2) := by
    field_simp
    ring_nf
    rw [sq_sqrt (by positivity)]
    ring
  have hn : r * (nonlinearCost ε M (r/2) * (K/(r/2))) = nonlinearCost ε M (r/2) * (2*K) := by
    field_simp
  rw [mul_add, ← mul_assoc r _ H, mul_add,hl,hn]
  apply add_le_add
  · have ht := (half_le_self hr.le).trans hrt
    gcongr
  linarith [mul_le_mul_of_nonneg_right hc hK]

theorem interiorL2 (hε : 0 < ε) (hη : 0 < η) (q : D d) (hs : 0 < s)
    (hτ : 0 < τ) (hh : 0 < h) (hn : n = 1 ∨ n = 2)
    (hM : 0 ≤ M) (hm : ∀ r ∈ Icc s (s+τ), |amplitude hε hη q r| ≤ M)
    (hc : nonlinearCost ε M τ ≤ 1/4) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : ∀ p ∈ Icc s (s+τ), ∀ r : ℝ, 0 < r →
      Bound₂ (diffN h n (sweep (kernel ε r) (density (evolveD hε hη q p))))
        ((A / √r + B)*h^n)) :
    diffSize h n (evolveD hε hη q (s+τ)) ≤ interiorL2Cost A B τ * h^n := by
  let W := fun r => r * diffSize h n (evolveD hε hη q (s+r))
  have hw : ContinuousOn W (Icc 0 τ) := by
    refine continuous_id'.continuousOn.mul ((diffSize_cont hh hn).comp_continuousOn
      ((evolveD_mild hε hη q).2.1.comp (continuous_const.add continuous_id').continuousOn ?_))
    exact fun _ hr => add_nonneg hs.le hr.1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hu : ∀ K : ℝ, 0 ≤ K → (∀ r ∈ Ioc 0 τ, W r ≤ K) → ∀ r ∈ Ioc 0 τ,
      W r ≤ (2*A*√τ+τ*B)*h^n + K/2 := by
    intro K hK hk r hr
    have h₀ := half_pos hr.1
    have hr' := (half_le_self hr.1.le).trans hr.2
    have hp : s+r/2 ∈ Icc s (s+τ) :=
      ⟨le_add_of_nonneg_right h₀.le,add_le_add_right hr' _⟩
    have he := diffSize_update hε hη (evolveD hε hη q (s+r/2)) h₀ hh hn
      (M := M) (K := K/(r/2)) (by
        intro z hz
        unfold amplitude
        rw [← evolveD_add hε hη q (add_pos hs h₀).le hz.1.le]
        exact hm _ ⟨by linarith [hz.1], by linarith [hz.2,hr.2]⟩) (by
          intro z hz
          rw [← evolveD_add hε hη q (add_pos hs h₀).le hz.1.le, add_assoc, le_div_iff₀' h₀]
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz.1.le)
            (diffSize_nn _ _ _)).trans (hk _ ⟨add_pos h₀ hz.1, by linarith [hz.2,hr.2]⟩))
      (hl _ hp _ h₀)
    rw [← evolveD_add hε hη q (add_pos hs h₀).le h₀.le, add_assoc, add_halves] at he
    exact (mul_le_mul_of_nonneg_left he hr.1.le).trans
      (interiorL2_half hr.1 hr.2 hA hB (by positivity) hK
        ((nonlinearCost_mono hε hM hr').trans hc))
  have he := sup_absorb (B := C) (fun r hr => (le_abs_self _).trans
    (by rw [← Real.norm_eq_abs]; exact hC r (Ioc_subset_Icc_self hr))) hu (by positivity)
    τ ⟨hτ,le_rfl⟩
  rw [interiorL2Cost,div_mul_eq_mul_div,le_div_iff₀' hτ,mul_assoc 2]
  exact he

def FlowBound (hε : 0 < ε) (hη : 0 < η) (q : D d) (b M : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, ‖(evolveD hε hη q t).val‖ ≤ M

theorem flowBound_ball (hε : 0 < ε) (hη : 0 < η) (hb : 0 ≤ b) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : D d, ‖q.val‖ ≤ M → FlowBound hε hη q b C := by
  obtain ⟨C,hC,hc⟩ := segment_bound hε hη hb hM
  exact ⟨C,hC,fun q hq t ht =>
    (hc q.val hq t ht _ (ambientFlow_segment hε hη q.val ht.1)).le⟩

theorem FlowBound.amplitude {hε : 0 < ε} {hη : 0 < η} {q : D d}
    (hf : FlowBound hε hη q b M) (ht : t ∈ Icc 0 b) :
    |amplitude hε hη q t| ≤ 7*M := amplitude_le_of_norm hε hη (hf t ht)

theorem strip_diffSize (hε : 0 < ε) (hη : 0 < η) (ha : 0 < a) (b : ℝ)
    (hM : 0 ≤ M) (hn : n = 1 ∨ n = 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : ∀ q : D d, FlowBound hε hη q b M → ∀ p ∈ Icc (a/2) b, ∀ r : ℝ, 0 < r →
      ∀ h : ℝ, 0 < h → Bound₂ (diffN h n (sweep (kernel ε r) (density (evolveD hε hη q p))))
        ((A / √r + B)*h^n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : D d, FlowBound hε hη q b M → ∀ t ∈ Icc a b,
      ∀ h : ℝ, 0 < h → diffSize h n (evolveD hε hη q t) ≤ C * h^n := by
  obtain ⟨τ,hτ,hτ',hc⟩ := short_nonlinearCost ε (7*M) (half_pos ha)
  refine ⟨_,interiorL2Cost_nn hA hB hτ,fun q hq t ht h hh => ?_⟩
  have h₀ : a/2 ≤ t-τ := by linarith [ht.1]
  have hs := (half_pos ha).trans_le h₀
  have hsub : Icc (t-τ) (t-τ+τ) ⊆ Icc (a/2) b :=
    Icc_subset_Icc h₀ (by simpa using ht.2)
  simpa only [sub_add_cancel] using interiorL2 hε hη q hs hτ hh hn (by positivity)
    (fun p hp => hq.amplitude ⟨hs.le.trans hp.1,(hsub hp).2⟩) hc hA hB
    (fun p hp r hr => hl q hq p (hsub hp) r hr h hh)

theorem strip_differences (hε : 0 < ε) (hη : 0 < η) (ha : 0 < a) (b : ℝ)
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : D d, FlowBound hε hη q b M → ∀ t ∈ Icc a b,
      ∀ h : ℝ, 0 < h → ∀ n : ℕ, n = 1 ∨ n = 2 →
        diffSize h n (evolveD hε hη q t) ≤ C * h^n := by
  have hk := heatCost_pos hε
  obtain ⟨L,hL,hl⟩ := strip_diffSize (d := d) hε hη (half_pos ha) b hM (.inl rfl)
    (show 0 ≤ heatCost ε * √(M+‖refExcess‖) by positivity) (size₂_nn refD)
    (fun q hq p hp r hr h hh => by
      have hp' := (half_pos (half_pos ha)).trans_le hp.1
      rw [pow_one]
      exact initial_heat_one hε hη hp' hr (hq p ⟨hp'.le,hp.2⟩) hh)
  obtain ⟨K,hK,hk⟩ := strip_diffSize (d := d) hε hη ha b hM (.inr rfl)
    (show 0 ≤ heatCost ε * L by positivity) le_rfl
    (fun q hq p hp r hr h hh => initial_heat_two hε hη ((half_pos ha).trans_le hp.1)
      hr hh (by simpa only [pow_one] using hl q hq p hp h hh))
  refine ⟨max L K, le_max_of_le_left hL,fun q hq t ht h hh n hn => ?_⟩
  rcases hn with rfl | rfl
  · exact (hl q hq t ⟨(half_le_self ha.le).trans ht.1,ht.2⟩ h hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (hk q hq t ht h hh).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end PeriodicFronts

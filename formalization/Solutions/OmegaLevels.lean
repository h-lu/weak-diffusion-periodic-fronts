module
public import Solutions.Crossing
import Mathlib.Tactic.Linarith

/-!
# Both directions of motion on every level in a limit set

A strictly inward level on all complete trajectories would trap the late
original trajectory. Use time steps in [1,2], so joint continuity is only
required at positive times. This works for the sensor as well as the field.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η c : ℝ} {U : Evolution d} {q : D d} {G : X d → ℝ}

theorem interval_steps {P : ℝ → Prop} {a : ℝ} (h : P a)
    (hs : ∀ r : ℝ, a ≤ r → P r → ∀ t ∈ Icc (1:ℝ) 2, P (r+t)) :
    ∀ s : ℝ, a+1 ≤ s → P s := by
  have he : ∀ n : ℕ, ∀ s : ℝ, a+1 ≤ s → s ≤ a+1+n → P s := by
    intro n
    induction n with
    | zero =>
      intro s h₁ h₂
      rw [show s = a+1 by norm_num at h₂; linarith]
      exact hs a le_rfl h 1 ⟨le_rfl,by norm_num⟩
    | succ n ih =>
      intro s h₁ h₂
      rcases le_total s (a+2) with ht|ht
      · simpa using hs a le_rfl h (s-a) ⟨by linarith,by linarith⟩
      push_cast at h₂
      simpa using hs (s-1) (by linarith) (ih _ (by linarith) (by linarith)) 1
        ⟨le_rfl,by norm_num⟩
  intro s hs
  obtain ⟨n,hn⟩ := exists_nat_gt (s-a)
  exact he n s hs (by linarith)

theorem Plan.Dynamics.trap (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hG : Continuous G)
    (ht : ∀ Y, CompleteIn ε η (omega U q) Y → G (Y 0) ≤ c →
      ∀ t ∈ Icc (1:ℝ) 2, G (Y t) < c)
    {x : X d} (hx : x ∈ omega U q) (hx' : G x < c) :
    ∀ y ∈ omega U q, G y ≤ c := by
  let A := {x : X d | G x ≤ c → ∀ t ∈ Icc (1:ℝ) 2, G (evolveX hε hη (base x) t) < c}
  have ha : omega U q ⊆ interior A := by
    intro p hp
    rw [mem_interior_iff_mem_nhds]
    by_cases hc : G p ≤ c
    · obtain ⟨Y,hy,rfl⟩ := (h.2 q).2.2.2 p hp
      have ev : ∀ᶠ r in 𝓝 (Y 0), ∀ t ∈ Icc (1:ℝ) 2, G (evolveX hε hη (base r) t) < c := by
        apply isCompact_Icc.eventually_forall_of_forall_eventually
        intro t ht'
        have hp' := one_pos.trans_le ht'.1
        refine ((hG.tendsto _).comp (evolveX_tendsto hε hη hp'
          (((continuous_base _).tendsto _).comp (continuous_fst.tendsto (Y 0,t)))
          (continuous_snd.tendsto _))).eventually_lt_const ?_
        rw [evolveX_complete hε hη hy.1 _ hp'.le,zero_add]
        exact ht Y hy hc t ht'
      exact ev.mono fun r hr _ => hr
    exact ((hG.tendsto p).eventually_const_lt (lt_of_not_ge hc)).mono fun r hr h' =>
      (hr.not_ge h').elim
  obtain ⟨a,ha'⟩ := eventually_atTop.mp (omega_eventually (h.2 q).1 isOpen_interior ha)
  obtain ⟨b,hb,eb⟩ := frequently_atTop.mp ((omega_iff_cluster.mp hx).frequently
    ((hG.tendsto x).eventually_lt_const hx')) (max 1 a)
  have he : ∀ t : ℝ, b+1 ≤ t → G (U q t) ≤ c := by
    refine interval_steps (P := fun t => G (U q t) ≤ c) (le_of_lt eb) ?_
    intro r hr hg t ht'
    have h₁ := (le_max_right _ _).trans (hb.trans hr)
    have h₂ := one_pos.trans_le ((le_max_left _ _).trans (hb.trans hr))
    have h₃ := one_pos.trans_le ht'.1
    rw [← h.1.2.2.2.1 q _ _ h₂ h₃.le,wellPosed_unique h.1.1 hε hη _ h₃]
    exact (interior_subset (ha' r h₁) hg t ht').le
  intro y hy
  obtain ⟨t,ht',ht''⟩ := omega_sequence hy
  exact le_of_tendsto ((hG.tendsto y).comp ht'') ((ht'.eventually (eventually_ge_atTop _)).mono
    fun i hi => he _ hi)

theorem Plan.Dynamics.up_level (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hG : Continuous G)
    (hd : ∀ Y, CompleteIn ε η (omega U q) Y → Differentiable ℝ (G ∘ Y))
    {x : X d} (hx : x ∈ omega U q) :
    ∃ Y t, CompleteIn ε η (omega U q) Y ∧ G (Y t) = G x ∧ 0 ≤ deriv (G ∘ Y) t := by
  by_contra! hh
  have hn (Y : ℝ → X d) (hy : CompleteIn ε η (omega U q) Y) (r : ℝ)
      (he : G (Y r) = G x) : deriv (G ∘ Y) r < 0 := hh Y r hy he
  have ht (Y : ℝ → X d) (hy : CompleteIn ε η (omega U q) Y)
      (he : G (Y 0) ≤ G x) (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) : G (Y t) < G x :=
    below_barrier (hd Y hy).continuous.continuousOn (one_pos.trans_le ht.1) he
      (fun r _ hr => ⟨_,(hd Y hy r).hasDerivAt,hn Y hy r hr⟩)
  obtain ⟨Y,hy,rfl⟩ := (h.2 q).2.2.2 x hx
  have hv := h.trap hε hη hG ht (hy.2 1).1 (ht Y hy le_rfl 1 ⟨le_rfl,by norm_num⟩)
  have hm : IsLocalMax (G ∘ Y) 0 := Eventually.of_forall fun t => hv _ (hy.2 t).1
  exact (hn Y hy 0 rfl).ne (hm.hasDerivAt_eq_zero (hd Y hy 0).hasDerivAt)

theorem Plan.Dynamics.down_level (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hG : Continuous G)
    (hd : ∀ Y, CompleteIn ε η (omega U q) Y → Differentiable ℝ (G ∘ Y))
    {x : X d} (hx : x ∈ omega U q) :
    ∃ Y t, CompleteIn ε η (omega U q) Y ∧ G (Y t) = G x ∧ deriv (G ∘ Y) t ≤ 0 := by
  obtain ⟨Y,t,hy,he,hi⟩ := h.up_level hε hη hG.neg (fun Y hy => (hd Y hy).neg) hx
  refine ⟨Y,t,hy,neg_injective he,?_⟩
  change 0 ≤ deriv (-(G ∘ Y)) t at hi
  exact neg_nonneg.mp (hi.trans_eq (hd Y hy t).hasDerivAt.neg.deriv)

theorem Plan.Dynamics.field_level (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    {x : X d} (hx : x ∈ omega U q) :
    ∃ p ∈ omega U q, stateField p = stateField x ∧ stateSensor p ≤ R (stateField x) := by
  obtain ⟨Y,t,hy,he,hi⟩ := h.up_level hε hη (stateField_cont _)
    (fun _ hy t => (hy.1.field_deriv t).differentiableAt) hx
  change 0 ≤ deriv (electric Y) t at hi
  rw [(hy.1.field_deriv t).deriv,beta,le_div_iff₀ hη,zero_mul] at hi
  refine ⟨_,(hy.2 t).1,he,?_⟩
  rw [← he]
  change sensor Y t ≤ R (electric Y t)
  linarith

variable {K : Set (X d)} {Y : ℝ → X d}

theorem Plan.CompleteIn.sensor_diff (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η) :
    Differentiable ℝ (sensor Y) := by
  obtain ⟨n,hn⟩ := h.fullProfile hε hη
  exact fun t => (hn.sensor_deriv h.1 hε hη t).differentiableAt

theorem Plan.Dynamics.sensor_level (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    {x : X d} (hx : x ∈ omega U q) :
    (∃ Y t, CompleteIn ε η (omega U q) Y ∧ sensor Y t = stateSensor x ∧
      0 ≤ deriv (sensor Y) t) ∧
    (∃ Y t, CompleteIn ε η (omega U q) Y ∧ sensor Y t = stateSensor x ∧
      deriv (sensor Y) t ≤ 0) :=
  ⟨h.up_level hε hη (stateSensor_cont _) (fun _ h => h.sensor_diff hε hη) hx,
    h.down_level hε hη (stateSensor_cont _) (fun _ h => h.sensor_diff hε hη) hx⟩

end PeriodicFronts

module
public import Solutions.FoldConfinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A limit set between the folds

On a late upward crossing in the negative field range, compression
forbids a fixed increase of the sensor. Tracking would require precisely
such an increase. This argument also applies to observation at d = 0.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η a r ρ δ : ℝ} {U : Evolution d} {q : D d} {K : Set (X d)}

theorem Plan.Dynamics.no_negative_crossing (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (ht : ∀ p ∈ omega U q, |R (stateField p)-stateSensor p| < 2*r)
    (ha : 0 < a) (hg : 4*r+ε/(a/2) < R (-(a/2))-R (-a))
    {x : X d} (hx : x ∈ omega U q) (hx' : stateField x < -a) :
    ∀ y ∈ omega U q, stateField y ≤ -(a/2) := by
  intro y hy
  by_contra! hy'
  obtain ⟨c,hc⟩ := eventually_atTop.mp (h.tracking_late ht)
  obtain ⟨t,ht,he⟩ := frequently_atTop.mp ((omega_iff_cluster.mp hx).frequently
    (((stateField_cont d).tendsto x).eventually_lt_const hx')) (max 1 c)
  obtain ⟨u,hu,hu'⟩ := frequently_atTop.mp ((omega_iff_cluster.mp hy).frequently
    (((stateField_cont d).tendsto y).eventually_const_lt hy')) t
  have ht' : 0 < t := (lt_max_of_lt_left one_pos).trans_le ht
  have hf : ContinuousOn (electric (U q)) (Icc t u) :=
    (stateField_cont _).comp_continuousOn (((h.1.1 q).1.2.1.1).mono (fun _ hs =>
      ht'.trans_le hs.1))
  change electric (U q) t < -a at he
  change -(a/2) < electric (U q) u at hu'
  obtain ⟨v,hv,ev,_,_⟩ := first_up hf hu he (by linarith)
  obtain ⟨w,hw,ew,hl,_⟩ := first_up (hf.mono (Icc_subset_Icc_left hv.1.le))
    hv.2 (show electric (U q) v < -(a/2) by linarith) hu'.le
  have hm := h.1.compress hε hη (ht'.trans hv.1) hw.1 (half_pos ha) (q := q)
    (fun z hz => by
      rcases hz.2.eq_or_lt with e|e
      · rw [e,ew]
      exact (hl _ ⟨hz.1,e⟩).le)
  have h₁ := (le_max_right _ _).trans (ht.trans hv.1.le)
  have h₂ := hc v h₁
  have h₃ := hc w (h₁.trans hw.1.le)
  rw [ev] at h₂
  rw [ew] at h₃
  linarith only [hg,hm,(abs_lt.mp h₂).1,(abs_lt.mp h₃).2]

theorem Plan.Dynamics.no_positive_level (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hb : BetweenFolds (omega U q))
    (ht : ∀ p ∈ omega U q, |R (stateField p)-stateSensor p| < 2*r)
    (ha : a ∈ Icc eL eR) (hg : 4*r < R a-sZero) :
    ∀ x ∈ omega U q, stateField x ≤ a := by
  intro x hx
  by_contra! he
  obtain ⟨Y,t,hy,hs,hd⟩ := (h.sensor_level hε hη hx).2
  have hn : stateField (Y t) < 0 := lt_of_not_ge (fun h' =>
    hd.not_gt (hy.sensor_pos hε hη h'))
  have h₁ : R (stateField (Y t)) < sZero :=
    R_middle (hb _ (hy.2 t).1) ⟨outer_signs.1.le,outer_signs.2.le⟩ hn
  have h₂ := R_middle ha (hb x hx) he
  change stateSensor (Y t) = stateSensor x at hs
  linarith only [hg,h₁,h₂,hs,(abs_lt.mp (ht x hx)).2,(abs_lt.mp (ht _ (hy.2 t).1)).1]

theorem Invariant.compressed_low (h : Invariant ε η K)
    (hne : K.Nonempty) (ha : 0 < a) (hε : 4*ε/7/a < sLow-floorS d)
    (he : ∀ p ∈ K, stateField p ≤ -a) : False := by
  obtain ⟨p,hp,_,_,_,_,eq,_⟩ := h.field_range hne
  have hv := h.visc
  have h₁ := (h.upper_reading ha he hp).trans
    (Scalar.reading_small (by positivity) (by positivity) ha)
  have h₂ : sLow ≤ R (stateField p) := low_le_R
    ((he _ hp).trans (by linarith [outer_signs.2]))
  linarith

theorem Plan.Dynamics.confined (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hb : BetweenFolds (omega U q))
    (ht : ∀ p ∈ omega U q, |R (stateField p)-stateSensor p| < 2*r)
    (ha : 0 < a) (ha' : a < 1/10)
    (hg : 4*r+ε/(a/2) < R (-(a/2))-R (-a)) (hg' : 4*r < R a-sZero)
    (hc : 5*(4*ε/7) < (a/2)^3)
    (hl : floorS d < sLow → 4*ε/7/(a/2) < sLow-floorS d) :
    Settled ε η U q ∨ (∀ p ∈ omega U q, |stateField p| ≤ a) := by
  by_cases h' : ∃ x ∈ omega U q, stateField x < -a
  · left
    obtain ⟨x,hx,he⟩ := h'
    have hu := h.no_negative_crossing hε hη ht ha hg hx he
    have hi := h.invariant hε hη q
    rcases lt_or_ge (floorS d) sLow with hs|hs
    · exact False.elim (hi.compressed_low ⟨x,hx⟩ (half_pos ha) (hl hs) hu)
    exact hi.compressed ⟨x,hx⟩ hs (half_pos ha) hc hu (.inr (fun p hp => (hb p hp).1))
  push Not at h'
  right
  intro p hp
  have hm : a ∈ Icc eL eR := ⟨by linarith [outer_signs.1],by linarith [er_bound.1]⟩
  exact abs_le.mpr ⟨h' _ hp,h.no_positive_level hε hη hb ht hm hg' p hp⟩



theorem confined_small (d : ℝ) (hδ : 0 < δ) :
    Small fun ε η => ∀ U : Evolution d, Dynamics ε η U → ∀ q : D d,
      (∃ ρ, Slab (omega U q) ρ) → BetweenFolds (omega U q) →
      Settled ε η U q ∨ Middle (omega U q) δ := by
  obtain ⟨c,hc,hc'⟩ := Metric.continuousAt_iff.mp (continuous_R.continuousAt (x := 0))
    (δ/3) (by positivity)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/10)
    (lt_min hc (show 0 < δ/3 by positivity)))
  obtain ⟨ha₁,ha₂,ha₃⟩ := (lt_min_iff.mp ha').imp_right lt_min_iff.mp
  have hneg : R (-a) < R (-(a/2)) := R_middle
    ⟨by linarith [el_bound.2],by linarith [er_bound.1]⟩
    ⟨by linarith [el_bound.2],by linarith [er_bound.1]⟩ (by linarith)
  have hpos : sZero < R a := R_middle
    ⟨outer_signs.1.le,outer_signs.2.le⟩ ⟨by linarith [el_bound.2],by linarith [er_bound.1]⟩ ha
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (show 0 < δ/6 by positivity)
    (lt_min (show 0 < (R (-(a/2))-R (-a))/4 by linarith)
      (show 0 < (R a-sZero)/4 by linarith)))
  obtain ⟨hr₁,hr₂,hr₃⟩ := (lt_min_iff.mp hr').imp_right lt_min_iff.mp
  have he₁ := ((visc_zero.div_const (a/2)).const_add (4*r)).eventually_lt_const
    (show 4*r+0/(a/2) < R (-(a/2))-R (-a) by rw [zero_div]; linarith)
  have he₂ := (((visc_zero.const_mul 4).div_const 7).const_mul 5).eventually_lt_const
    (show 5*(4*0/7) < (a/2)^3 by simpa using pow_pos (half_pos ha) 3)
  have he₃ : ∀ᶠ z in quadrant, floorS d < sLow → 4*z.1/7/(a/2) < sLow-floorS d := by
    by_cases hS : floorS d < sLow
    · exact ((((visc_zero.const_mul 4).div_const 7).div_const (a/2)).eventually_lt_const
        (by simp [sub_pos.mpr hS] : 4*0/7/(a/2) < sLow-floorS d)).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hs => False.elim (hS hs)
  apply small_iff.mpr
  filter_upwards [positive_params,(fast_small hr).ev,he₁,he₂,he₃] with z hz hf h₁ h₂ h₃
  rintro V hv u ⟨ρ,hs⟩ hb
  have ht {p : X d} (hp : p ∈ omega V u) := (hv.invariant hz.1 hz.2 u).tracking hs hf hb hp
  rcases hv.confined hz.1 hz.2 hb (fun _ hp => ht hp) ha ha₁ h₁ (by linarith) h₂ h₃ with hh|hh
  · exact Or.inl hh
  right
  intro p hp
  have hq := hh p hp
  have hg := hc' (x := stateField p) (by rw [Real.dist_eq,sub_zero]; exact hq.trans_lt ha₂)
  rw [Real.dist_eq] at hg
  change |R (stateField p)-sZero| < _ at hg
  change |stateField p| + |stateSensor p -sZero| ≤ δ
  have hv' := ht hp
  rw [abs_sub_comm] at hv'
  linarith only [abs_sub_le (stateSensor p) (R (stateField p)) sZero,hg,hv',hq,ha₃,hr₁]

end PeriodicFronts

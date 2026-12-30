module
public import Solutions.LegDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two passage laws on complete trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η a b r γ L : ℝ} {K : Set (X d)} {Y : ℝ → X d}

abbrev ToRight (Y : ℝ → X d) (a b r : ℝ) :=
  GateRun (electric Y) (sensor Y) jPlus sLow a b r

abbrev ToLeft (Y : ℝ → X d) (a b r : ℝ) :=
  GateRun (-(electric Y)) (-(sensor Y)) (-jMinus) (-sHigh) a b r

theorem GateRun.left_eq (h : ToLeft Y a b r) : electric Y b = jMinus :=
  neg_injective h.endpoint

theorem GateRun.left_first (h : ToLeft Y a b r) {t : ℝ} (ht : t ∈ Ico a b) :
    jMinus < electric Y t := neg_lt_neg_iff.mp (h.first t ht)

theorem GateRun.left_close (h : ToLeft Y a b r) : |sensor Y b - sHigh| ≤ 20*r := by
  simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm sHigh] using h.close

theorem GateRun.left_transverse (h : ToLeft Y a b r) (hc : ClassicalOn ε η univ Y) :
    deriv (electric Y) b < 0 :=
  neg_pos.mp (h.transverse.trans_eq (hc.field_deriv b).differentiableAt.hasDerivAt.neg.deriv)

theorem Invariant.to_right (h : Invariant ε η K) (hs : Slab K r) (hr : DoorSize r)
    (hf : FastBox ε η r) (hγ : 0 < γ) (hb : ∀ p ∈ K, floorS d + 8*γ ≤ stateSensor p)
    (hε : 4*ε < γ*separation d γ) (hy : CompleteIn ε η K Y) (ha : electric Y a < eL) :
    ∃ b, ToRight Y a b r ∧ b-a ≤ legTime d γ + 1 := by
  obtain ⟨t,ht,he⟩ := h.left_time hs hr hγ hb hε hy a
  obtain ⟨b,h₁,h₂⟩ := (hy.leg_left h.visc h.relax hs a).gate_run hr hf hr.left le_rfl
    ha ht.1 he.le (fun z _ => (hs.sensor _ (hy.2 z).1).1)
  exact ⟨b,h₁,by linarith [ht.2]⟩

theorem Invariant.to_left (h : Invariant ε η K) (hs : Slab K r) (hr : DoorSize r)
    (hf : FastBox ε η r) (hγ : 0 < γ) (hb : ∀ p ∈ K, floorS d + 8*γ ≤ stateSensor p)
    (hy : CompleteIn ε η K Y) (ha : eR < electric Y a) :
    ∃ b, ToLeft Y a b r ∧ b-a ≤ legTime d γ + 1 := by
  obtain ⟨t,ht,he⟩ := h.right_time hs hr hγ hb hy a
  have hl : reverseR (-eR) = -sHigh := by rw [reverseR,neg_neg]; rfl
  obtain ⟨b,h₁,h₂⟩ := (hy.leg_right h.visc h.relax hs a).gate_run hr hf hr.right le_rfl
    (neg_lt_neg ha) ht.1 (neg_le_neg he.le) (fun z _ => by
      rw [hl,Pi.neg_apply]
      have hh : sensor Y z ≤ sHigh+20*r := (hs.sensor _ (hy.2 z).1).2
      linarith)
  rw [hl] at h₁
  exact ⟨b,h₁,by linarith [ht.2]⟩

theorem Invariant.upper_confined (h : Invariant ε η K) (hs : Slab K r) (hr : DoorSize r)
    (hf : FastBox ε η r) (he : ∀ p ∈ K, eL < stateField p) : BetweenFolds K := by
  intro p hp
  refine ⟨(he _ hp).le,le_of_not_gt fun hh => ?_⟩
  obtain ⟨γ,hγ,hb⟩ := h.buffer ⟨p,hp⟩
  obtain ⟨Y,hy,rfl⟩ := h.through _ hp
  obtain ⟨b,hb',_⟩ := h.to_left hs hr hf hγ hb hy (a := 0) hh
  have hv : eL < electric Y b := he _ (hy.2 b).1
  rw [hb'.left_eq] at hv
  exact field_numbers.2.1.not_gt hv

/-- The two passage conclusions and the common short-interval modulus. -/
structure Passages (ε η r L : ℝ) (Y : ℝ → X d) : Prop where
  classical : ClassicalOn ε η univ Y
  doors : DoorSize r
  fast : FastBox ε η r
  modulus : ∀ a b, a ≤ b → |sensor Y b - sensor Y a| ≤ 15*(b-a) + 4*ε
  left : ∀ a, electric Y a < eL → ∃ b, ToRight Y a b r ∧ b-a ≤ L
  right : ∀ a, eR < electric Y a → ∃ b, ToLeft Y a b r ∧ b-a ≤ L

theorem Invariant.passages (h : Invariant ε η K) (hs : Slab K r) (hr : DoorSize r)
    (hf : FastBox ε η r) (hγ : 0 < γ) (hS : floorS d+8*γ ≤ sLow-20*r)
    (hε : 4*ε < γ*separation d γ) (hy : CompleteIn ε η K Y) :
    Passages ε η r (legTime d γ + 1) Y := by
  have hb : ∀ p ∈ K, floorS d+8*γ ≤ stateSensor p := fun _ hp =>
    hS.trans (hs.sensor _ hp).1
  exact ⟨hy.1,hr,hf,fun _ _ hab => hy.physical_modulus h.visc h.relax hab
    (fun t _ => hs.field _ (hy.2 t).1),fun _ ha => h.to_right hs hr hf hγ hb hε hy ha,
    fun _ ha => h.to_left hs hr hf hγ hb hy ha⟩

end PeriodicFronts

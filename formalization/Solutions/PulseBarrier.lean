module
public import Solutions.PulseEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two moving barriers for a delayed mass deficit on the entire line
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {Q : ℝ → D d} {a S C L m r : ℝ}

/-- Inward transport in the far field, measured using the actual centre mass. -/
structure Inward (ε : ℝ) (Q : ℝ → D d) (n : ST) (a S C : ℝ) : Prop where
  profile : HasProfile ε Q n
  decay : 0 < a
  radius : 0 < S
  bound : 0 < C
  scale : ∀ t : ℝ, 0 ≤ t → |centre (Q t)| ≤ C
  speed : ∀ t : ℝ, 0 < t → |coeff Q t| ≤ C
  motion : ∀ t : ℝ, 0 < t → ∃ v, HasDerivAt (fun s => centre (Q s)) v t ∧
    ∀ r : ℝ, S ≤ r → ε*a ≤ v + transport Q n t r

def wall (A : ℝ → ℝ) (k b : ℝ) : ST := fun t r => b*Real.exp (A t+k*r)

theorem wall_space (A : ℝ → ℝ) (k b t r : ℝ) :
    HasDerivAt (wall A k b t) (k*wall A k b t r) r :=
  (((((hasDerivAt_id' r).const_mul k).const_add (A t)).exp).const_mul b).congr_deriv
    (by unfold wall; ring)

theorem wall_contact {A : ℝ → ℝ} {v : ℝ} (h : HasDerivAt A v t) (k b r : ℝ) :
    ContactDerivatives (wall A k b) t r (v*wall A k b t r)
      (fun x => k*wall A k b t x) (k*k*wall A k b t r) := by
  refine ⟨?_,Eventually.of_forall (wall_space A k b t),?_⟩
  · exact (((h.add_const (k*r)).exp).const_mul b).congr_deriv (by unfold wall; ring)
  exact ((wall_space A k b t r).const_mul k).congr_deriv (by ring)

theorem wall_cont {A : ℝ → ℝ} (h : ContinuousOn A (Ici 0)) (k b : ℝ) :
    ContinuousOn (Function.uncurry (wall A k b)) (Ici (0:ℝ) ×ˢ (univ : Set ℝ)) :=
  continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
    ((h.comp (continuousOn_fst (s := Ici (0:ℝ) ×ˢ (univ : Set ℝ)))
      (fun _ hx => hx.1)).add ((continuousOn_const (c := k)).mul continuousOn_snd)))

theorem wall_nn (A : ℝ → ℝ) (k : ℝ) {b : ℝ} (hb : 0 ≤ b) (t r : ℝ) :
    0 ≤ wall A k b t r := mul_nonneg hb (Real.exp_pos _).le

theorem wall_ge (A : ℝ → ℝ) (k : ℝ) {b : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ A t+k*r) :
    b ≤ wall A k b t r :=
  le_mul_of_one_le_right hb (Real.one_le_exp_iff.mpr ht)

def floorWall (Q : ℝ → D d) (a S C ε L m b : ℝ) : ST := fun t r =>
  m - wall (fun s => a*(centre (Q s)+C+S)) (-a) b t r -
    wall (fun s => (ε+C)*s-L) 1 b t r

theorem floor_contact {v : ℝ} (h : HasDerivAt (fun s => centre (Q s)) v t)
    (a S C ε L m b r : ℝ) :
    let U := wall (fun s => a*(centre (Q s)+C+S)) (-a) b
    let V := wall (fun s => (ε+C)*s-L) 1 b
    ContactDerivatives (floorWall Q a S C ε L m b) t r
      (0-a*v*U t r-(ε+C)*V t r) (fun x => 0-(-a)*U t x-1*V t x)
      (0-(-a)*(-a)*U t r-1*1*V t r) := by
  have hm : ContactDerivatives (fun _ _ => m) t r 0 (fun _ => 0) 0 :=
    ⟨hasDerivAt_const _ _,Eventually.of_forall fun x => hasDerivAt_const x _,hasDerivAt_const _ _⟩
  have h₁ := wall_contact (((h.add_const C).add_const S).const_mul a) (-a) b r
  have h₂ : HasDerivAt (fun s => (ε+C)*s-L) (ε+C) t :=
    (((hasDerivAt_id' t).const_mul (ε+C)).sub_const L).congr_deriv (by ring)
  exact (hm.sub h₁).sub (wall_contact h₂ 1 b r)

theorem floor_inequality {v U V G J D : ℝ} (ha : 0 < a) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (he : ε*a ≤ v+D) (hd : |D| ≤ C) :
    0-a*v*U-(ε+C)*V-(ε*J+D*G) ≤
      ε*(0-(-a)*(-a)*U-1*1*V-J) + D*(0-(-a)*U-1*V-G) + 0 := by
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg ha.le hu),
    mul_le_mul_of_nonneg_right (abs_le.mp hd).2 hv]

namespace Inward
variable (h : Inward ε Q n a S C)
include h

theorem transfer (hε : 0 < ε) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ r : ℝ, -B ≤ missing (Q t) r)
    (hi : ∀ r ∈ Icc S L, m ≤ missing (Q 0) r) (ht : 0 ≤ t) (r : ℝ) :
    floorWall Q a S C ε L m (m+B) t r ≤ missing (Q t) r := by
  let b := m+B
  let A := fun s => a*(centre (Q s)+C+S)
  let Z := fun s => (ε+C)*s-L
  let u := fun s x => floorWall Q a S C ε L m b s x - missing (Q s) x
  have hp : 0 ≤ b := add_nonneg hm.le hB
  have h₁ := wall_nn A (-a) hp
  have h₂ := wall_nn Z 1 hp
  have hl (s : ℝ) (hs : 0 ≤ s) (x : ℝ) (hx : x ≤ S) : u s x ≤ 0 := by
    have he := wall_ge A (-a) hp (t := s) (r := x) (by
      dsimp only [A]
      linarith only [mul_nonneg h.decay.le
        (show 0 ≤ centre (Q s)+C+S-x by linarith [(abs_le.mp (h.scale s hs)).1])])
    change m - wall A (-a) b s x - wall Z 1 b s x - missing (Q s) x ≤ 0
    change m+B ≤ _ at he
    linarith only [he,h₂ s x,hb s hs x]
  have hA : ContinuousOn A (Ici 0) := continuousOn_const.mul
    ((((centre_cont d).comp_continuousOn h.profile.path).add continuousOn_const).add
      continuousOn_const)
  have hZ : ContinuousOn Z (Ici 0) :=
    (continuousOn_const.mul continuousOn_id).sub continuousOn_const
  have hc : ContinuousOn (Function.uncurry u) (Icc 0 t ×ˢ (univ : Set ℝ)) :=
    (((continuousOn_const.sub (wall_cont hA (-a) b)).sub (wall_cont hZ 1 b)).sub
      (missing_path h.profile)).mono (fun _ hx => ⟨hx.1.1,hx.2⟩)
  have hu : ∀ s ∈ Icc (0:ℝ) t, ∀ x, u s x ≤ b := by
    intro s hs x
    change m - wall A (-a) b s x - wall Z 1 b s x - missing (Q s) x ≤ m+B
    linarith only [h₁ s x,h₂ s x,hb s hs.1 x]
  have hi' : ∀ x, u 0 x ≤ 0 := by
    intro x
    rcases le_total x S with hx|hx
    · exact hl 0 le_rfl _ hx
    change m - wall A (-a) b 0 x - wall Z 1 b 0 x - missing (Q 0) x ≤ 0
    rcases le_total x L with he|he
    · linarith only [h₁ 0 x,h₂ 0 x,hi x ⟨hx,he⟩]
    have hh := wall_ge Z 1 hp (t := 0) (r := x) (by dsimp only [Z]; linarith)
    change m+B ≤ _ at hh
    linarith only [h₁ 0 x,hh,hb 0 le_rfl x]
  have hh : ∀ s ∈ Icc (0:ℝ) t, ∀ x, u s x ≤ 0+0*(s-0) := by
    refine parabolic_upper hε h.bound.le le_rfl le_rfl hc hu hi' ?_
    intro s hs x hx
    have hr := le_of_not_ge (fun ha => hx.not_ge (hl s hs.1.le _ ha))
    obtain ⟨v,hv,he⟩ := h.motion s hs.1
    have hd := (transport_abs h.profile hs.1 x).trans (h.speed _ hs.1)
    exact ⟨_,_,_,_,(floor_contact hv a S C ε L m b x).sub (missing_contact h.profile hs.1 x),
      hd,floor_inequality h.decay (h₁ s x) (h₂ s x) (he x hr) hd⟩
  exact sub_nonpos.mp (show u t r ≤ 0 by simpa using hh t (right_mem_Icc.mpr ht) r)

end Inward
end Pulse
end PeriodicFronts

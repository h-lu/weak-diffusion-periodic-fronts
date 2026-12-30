module
public import Solutions.PulseBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive drift margin obtained from the centre slope of the physical front
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {M δ r : ℝ}

def tolerance (ε M : ℝ) := min 1 (min (1/(8*M)) (ε/(360*M*M)))

theorem tolerance_pos (hε : 0 < ε) (hM : 0 < M) : 0 < tolerance ε M := by
  unfold tolerance
  positivity

theorem margin {E b b' L h : ℝ} (hε : 0 < ε) (hM : 0 < M) (hd : δ ≤ tolerance ε M)
    (he : |E| ≤ 20*M) (hb : b ∈ Icc (0:ℝ) 1) (hp : |b-1/2| ≤ 2*δ)
    (hi : 1 ≤ 2*M*h) (hq : |b'-h| ≤ 2*δ) (hl : 1-5*δ ≤ L) (hu : L ≤ 1) :
    ε*(1/(2*M)) ≤ 4*E*(b*(1-b))+4*ε*b' + -E*L := by
  have hd' := le_min_iff.mp (le_min_iff.mp hd).2
  have h₁ := (le_div_iff₀ (by positivity : 0 < 8*M)).mp hd'.1
  have h₂ := (le_div_iff₀ (by positivity : 0 < 360*M*M)).mp hd'.2
  have h₃ : 1 ≤ 4*M*b' := by
    linarith only [hi,h₁,mul_le_mul_of_nonneg_left (abs_le.mp hq).1 hM.le]
  have h₄ : 4*b*(1-b) ≤ 1 := by nlinarith only [sq_nonneg (2*b-1)]
  have h₅ : 1-4*δ ≤ 4*b*(1-b) := by
    have h₆ : |2*b-1| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
    have h₇ : |2*b-1| ≤ 4*δ := by rw [abs_le]; constructor <;>
      linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2]
    have h₈ := (mul_le_of_le_one_right (abs_nonneg _) h₆).trans h₇
    rw [← sq,sq_abs] at h₈
    linarith only [h₈]
  have h₉ : |4*b*(1-b)-L| ≤ 9*δ := by
    rw [abs_le]
    constructor <;> linarith only [hl,hu,h₄,h₅]
  have ha := mul_le_mul he h₉ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ha
  rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 2*M)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hε.le,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hM.le]

namespace Band
variable (h : Band Y n M) (hn : FullProfile ε Y n)
include h

theorem centre_bound (hp : dist p (Y t) ≤ 1) : |centre (base p)| ≤ 20*M := by
  rw [dist_regular] at hp
  linarith only [abs_sub_abs_le_abs_sub (centre (base p)) (centre (base (Y t))),
    centre_lip (base p) (base (Y t)),h.mass t,hp,
    dist_nonneg (x := jet p) (y := jet (Y t)),h.large]

theorem field_bound (hp : dist p (Y t) ≤ 1) : |F (PeriodicFronts.field (base p))| ≤ 20*M := by
  rw [dist_regular] at hp
  rw [F,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 7)]
  have he := h.field t
  unfold electric at he
  linarith only [abs_sub_abs_le_abs_sub (PeriodicFronts.field (base p)) (PeriodicFronts.field (base (Y t))),
    field_dist_le (base p) (base (Y t)),he,hp,
    dist_nonneg (x := jet p) (y := jet (Y t)),h.large]

include hn

theorem good_point {u : ℝ → ℝ} (hε : 0 < ε) (hu : ContDiff ℝ 2 u)
    (hv : u =ᵐ[volume] density (base p)) (hb : ∀ z, u z ∈ Icc (0:ℝ) 1)
    (hp : dist p (Y t) ≤ tolerance ε M) (hr : M/tolerance ε M ≤ r) :
    let E := F (PeriodicFronts.field (base p))
    ε*(1/(2*M)) ≤ 4*E*(u d*(1-u d)) + 4*ε*deriv u d + -E*(u (d+r)-u (d-r)) := by
  have hh : dist (jet p) (jet (Y t)) ≤ tolerance ε M := by
    rw [dist_regular] at hp
    exact (le_add_of_nonneg_left dist_nonneg).trans hp
  have hi (x : ℝ) := point_gap hu ((hn.space t).of_le (by simp)) hv (hn.version t) x
  have h₂ := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := (hi d).1.trans h₂
  rw [hn.half t] at h₁
  refine margin hε h.pos le_rfl (h.field_bound (hp.trans (min_le_left _ _)))
    (hb d) h₁ (h.slope t) ((hi d).2.trans h₂) ?_ ?_
  · have he := h.contrast_lower hn (tolerance_pos hε h.pos) hr t
    unfold contrast at he
    linarith only [he,(abs_le.mp ((hi (d+r)).1.trans h₂)).1,
      (abs_le.mp ((hi (d-r)).1.trans h₂)).2]
  linarith only [(hb (d+r)).2,(hb (d-r)).1]

theorem inward (hε : 0 < ε) (hη : 0 < η) (p : X d)
    (hc : ∀ t : ℝ, 0 ≤ t → ∃ θ, dist (evolveX hε hη (base p) t) (Y θ) ≤ tolerance ε M) :
    Inward ε (evolveD hε hη (base p)) (evolveN hε hη (base p))
      (1/(2*M)) (M/tolerance ε M) (20*M) := by
  have hh := evolveN_hasProfile hε hη (base p)
  have hm := h.pos
  refine ⟨hh,by positivity,div_pos hm (tolerance_pos hε hm),by positivity,
    fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · obtain ⟨θ,he⟩ := hc _ ht
    rw [← evolveX_base_nonneg hε hη p ht]
    exact h.centre_bound (he.trans (min_le_left _ _))
  · obtain ⟨θ,he⟩ := hc _ ht.le
    rw [coeff,← evolveX_base hε hη _ ht]
    exact h.field_bound (he.trans (min_le_left _ _))
  obtain ⟨θ,he⟩ := hc _ ht.le
  refine ⟨_,centre_rate hh (evolveN_regular hε hη _) ht,fun r hr => ?_⟩
  have hv := hh.version _ ht
  rw [← evolveX_base hε hη _ ht] at hv
  have hi := h.good_point hn hε ((evolveN_smooth hε hη (base p) ht).of_le (by simp))
    hv (hh.range _ ht) he hr
  dsimp only at hi
  rw [evolveX_base hε hη _ ht] at hi
  exact hi

end Band
end Pulse
end PeriodicFronts

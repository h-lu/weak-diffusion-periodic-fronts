module
public import Solutions.ReturnImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A returning datum of the coupled evolution in a parameter rectangle
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {C r k : ℝ}

theorem Launch.returning (h : Launch ε η d C r) (hε : 0 < ε) (hη : 0 < η)
    (hk : 0 < k) (h₀ : ∀ M : ℝ, 0 < M → 1 ≤ 2*M*k →
      (leftSection d M C (20*r)).Nonempty) :
    ∃ p : D d, ∃ b T, SectionTrip (evolveD hε hη p) r b T ∧ evolveD hε hη p T = p := by
  obtain ⟨M,hM,hm⟩ := return_self hε hη h (inv_pos.mpr hk)
  have hp := (inv_pos.mpr hk).trans_le hM
  have hs : 1 ≤ 2*M*k := by
    have he := mul_le_mul_of_nonneg_right hM hk.le
    rw [inv_mul_cancel₀ hk.ne'] at he
    linarith only [he]
  obtain ⟨p,hp',hf⟩ := return_fixed hε hη h hp (h₀ M hp hs) hm
  exact ⟨p,_,_,(SectionData.times hε hη hp' h).1,hf⟩

theorem returning_small (d : ℝ) (hs : floorS d < sLow) :
    Small fun ε η => ∀ hε : 0 < ε, ∀ hη : 0 < η, ∃ p : D d, ∃ r b T,
      SectionTrip (evolveD hε hη p) r b T ∧ evolveD hε hη p T = p := by
  obtain ⟨k,hk,h₀⟩ := section_seed (hs.trans band_order)
  obtain ⟨r,hr,hr'⟩ := door_size (show 0 < (sLow-floorS d)/28 by
    exact div_pos (sub_pos.mpr hs) (by norm_num))
  let C := 4*scaleBound d+2*k
  have hC : 4*scaleBound d < C := by unfold C; linarith
  have hv : 2*k ≤ C := by unfold C; linarith only [scale_pos d]
  have hp : 0 < r * launchGap d C r :=
    mul_pos hr.1 (pow_pos (div_pos hr.1 (by linarith only [scale_pos d,hC])) _)
  apply small_iff.mpr
  filter_upwards [(fast_small hr.1).ev,(visc_zero.const_mul 4).eventually_lt_const
    (show 4*0 < r * launchGap d C r by rwa [mul_zero])] with z hz hz'
  intro hε hη
  have h : Launch z.1 z.2 d C r := ⟨hr',hz,by linarith only [hr.2],hC,hz'⟩
  obtain ⟨p,b,T,ht,he⟩ := h.returning hε hη hk (h₀ C hv _ (by linarith only [hr.1]))
  exact ⟨p,r,b,T,ht,he⟩

end PeriodicFronts


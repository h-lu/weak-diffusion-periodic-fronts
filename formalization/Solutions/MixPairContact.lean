module
public import Solutions.MixPairMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two spatial tests and the common value relative to the anchor
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Envelope
variable (R : Envelope α k K)

theorem upper_at (hf : Smooth f) (hv : ∀ z ∈ openLevels, f |z| = f z)
    (hx : x ∈ levels) (heq : f x-M*R.P ε x = c) (hmax : ∀ z ∈ levels, f z-M*R.P ε z ≤ c) :
    operator f x ≤ M*operator (R.P ε) x - 2*B x*c := by
  have hh := levels_open hx
  have hs : Smooth (fun z => M*R.P ε z) := contDiffOn_const.mul (R.P_smooth ε)
  have hm : IsLocalMax (fun z => f z - M*R.P ε z) x := by
    refine even_max ?_ hx ?_
    · intro z hz
      simp only [hv z hz,R.P_even]
    intro z hz
    exact (hmax z hz).trans_eq heq.symm
  obtain ⟨hd,hu⟩ := maximum (hf.sub hs) hh hm
  change dx (fun z => f z-M*R.P ε z) x = 0 at hd
  change dxx (fun z => f z-M*R.P ε z) x ≤ 0 at hu
  rw [dx_sub hf hs hh,dx_scale (R.P_smooth ε) hh] at hd
  rw [dxx_sub hf hs hh,dxx_scale (R.P_smooth ε) hh] at hu
  unfold operator
  rw [← heq,sub_eq_zero.mp hd]
  linarith only [hu]

theorem lower_at (hf : Smooth f) (hv : ∀ z ∈ openLevels, f |z| = f z)
    (hy : y ∈ levels) (heq : f y+M*R.P ε y = c) (hmin : ∀ z ∈ levels, c ≤ f z+M*R.P ε z) :
    -operator f y ≤ M*operator (R.P ε) y + 2*B y*c := by
  have hs : Smooth (fun z => -1*f z) := contDiffOn_const.mul hf
  have hh := R.upper_at (M := M) (ε := ε) (c := -c) hs
    (fun z hz => by rw [hv z hz]) hy (by linarith only [heq])
      (fun z hz => by linarith only [hmin z hz])
  rw [operator,dx_scale hf (levels_open hy),dxx_scale hf (levels_open hy)] at hh
  unfold operator at hh ⊢
  linarith only [hh]

theorem pair_at (hf : Smooth f) (hv : ∀ z ∈ openLevels, f |z| = f z) (h₀ : f 0 = 0)
    (he : 0 ≤ ε) (hx : x ∈ levels) (hy : y ∈ levels) (ha : a₀ ∈ Icc k K)
    (hb : a₁ ∈ Icc k K) (hm : 0 ≤ M)
    (heq : f x-f y = M*(R.P ε x+R.P ε y))
    (hmax : ∀ z ∈ levels, ∀ u ∈ levels, f z-f u ≤ M*(R.P ε z+R.P ε u)) :
    a₀*operator f x - a₁*operator f y ≤ -(2*R.γ)*M*(R.P ε x+R.P ε y) := by
  let c := f x-M*R.P ε x
  have hl : f y+M*R.P ε y = c := by unfold c; linarith only [heq]
  have hu (z : ℝ) (hz : z ∈ levels) : f z-M*R.P ε z ≤ c := by
    linarith only [hmax z hz y hy,hl]
  have hd (u : ℝ) (h : u ∈ levels) : c ≤ f u+M*R.P ε u := by
    unfold c
    linarith only [hmax x hx u h]
  have hc : |c| ≤ M*R.P ε 0 := abs_le.mpr
    ⟨by linarith only [h₀,hu 0 zero_level],by linarith only [h₀,hd 0 zero_level]⟩
  refine le_trans ?_ (R.pair_margin he (levels_open hx) (levels_open hy) ha hb hm hc)
  rw [sub_eq_add_neg,← mul_neg]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (R.upper_at hf hv hx rfl hu) (R.elliptic.le.trans ha.1))
    (mul_le_mul_of_nonneg_left (R.lower_at hf hv hy hl hd) (R.elliptic.le.trans hb.1))

end Envelope

end Mix

end PeriodicFronts

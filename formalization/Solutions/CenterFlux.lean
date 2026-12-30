module
public import Solutions.CenterTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absolute integrability of the surviving mass times the pressure gradient
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def flux (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  survival d f w x * deriv (mirrorPress f w) x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem flux_int (hr : Regular f w) : IntegrableOn (flux d f w) levels := by
  obtain ⟨C,hc,h⟩ := survival_decay hn hf hw
  obtain ⟨L,_,hg⟩ := hr.bounded
  refine bounded_int (C := C*L) (((survival_cont hn hf hw).mono Ico_subset_Icc_self).mul
    hr.smooth_grad) (fun x hx => ?_)
  have he := hg x hx
  rw [abs_mul,abs_of_pos (B_pos (levels_open hx))] at he
  rw [flux,abs_mul]
  refine (mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (Green.B_lower hx)
    (abs_nonneg _)).trans he) hc.le

theorem survival_left (hz : z ∈ levels) :
    Tendsto (fun x => survival d f w x * (press f w x - press f w z))
      (𝓝[>] z) (𝓝 0) := by
  have hc : ContinuousOn (fun x => survival d f w x * (press f w x - press f w z)) levels :=
    ((survival_cont hn hf hw).mono Ico_subset_Icc_self).mul
      ((press_cont hf hw).sub continuousOn_const)
  have he := (hc z hz).tendsto.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT hz.2) (fun _ hx => ⟨hz.1.trans hx.1.le,hx.2⟩)))
  simpa only [sub_self,mul_zero] using he

theorem survival_right (hz : z ∈ levels) :
    Tendsto (fun x => survival d f w x * (press f w x - press f w z))
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨a,b,_,_,hb'⟩ := bracket hf hw
  obtain ⟨C,_,h⟩ := survival_decay hn hf hw
  have he : Tendsto (fun x : ℝ => C*(1-x)*b) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => C*(1-x)*b) :=
      (continuous_const.mul (continuous_const.sub continuous_id')).mul continuous_const
    simpa only [sub_self,mul_zero,zero_mul] using
      ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  rw [Real.norm_eq_abs,abs_mul]
  have hd := bounded_diff (x := press f w x) (y := press f w z)
    ⟨(press_pos hf hw hx).le,(hb' _ hx).2⟩ ⟨(press_pos hf hw hz).le,(hb' _ hz).2⟩
  exact mul_le_mul (h x hx) hd (abs_nonneg _) ((abs_nonneg _).trans (h x hx))

end CenterLaw

end PeriodicFronts

module
public import Solutions.CeilingMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The sharp comparison height for all time slices of a limiting sample
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : SampleLimit A W k M G) (hs : floorS d < sLow) (hw : Speed w)
include h hs hw

theorem window_bound (hl : l ∈ levels) (hp : 4*cap d/3 < p)
    (T : ℝ) (hx : x ∈ Icc (-l) l) : height l (cap d) (G T) x ≤ p := by
  let C := M / B l + cap d
  have hM := ((h.readout T).read _ low_band).M_pos
  have hR := cap_pos hs
  have hC : 0 < C := add_pos (div_pos hM (B_pos (levels_open hl))) hR
  have hp' : 0 < p := by linarith only [hR,hp]
  have hδ := loss_pos hp hM
  have hi (y : ℝ) (hy : y ∈ Icc (-l) l) : y ∈ openLevels :=
    abs_lt.mp ((abs_le.mpr hy).trans_lt hl.2)
  refine past_max (F := fun u => height l (cap d) (G u)) (C := C)
    ?_ ?_ ?_ ?_ (mul_pos (div_pos hp' hC) hδ) ?_ T hx
  · have hc : Continuous (parabola l) :=
      continuous_iff_continuousAt.mpr (fun y => (parabola_deriv l y).continuousAt)
    exact (hc.comp continuous_snd).continuousOn.mul
      (((Trajectory.slope_joint h).mono
        (show plane (Icc (-l) l) ⊆ plane openLevels from
          fun p hp => ⟨hp.1,hi _ hp.2⟩)).add continuousOn_const)
  · intro u y hy
    have hb := parabola_bounds hl hy
    exact (mul_le_mul_of_nonneg_left (local_upper (h.readout u) hl hy) hb.1).trans
      (mul_le_of_le_one_left hC.le hb.2)
  · intro u
    simpa [height,parabola] using hp'.le
  · intro u
    simpa [height,parabola] using hp'.le
  intro t y hy hm hmax
  have hy' := Ioo_subset_Icc_self hy
  have hb : p / C ≤ parabola l y :=
    (div_le_iff₀ hC).mpr (hm.trans
      (mul_le_mul_of_nonneg_left (local_upper (h.readout t) hl hy') (parabola_bounds hl hy').1))
  have hh := (div_pos hp' hC).trans_le hb
  have hd := (slope_time h hs hw (hi y hy') t).add_const (cap d)
  refine ⟨_,hd.const_mul (parabola l y),?_⟩
  have he := decline (h.readout t) hw hl hy' hh hp hm hmax
  exact (mul_le_mul_of_nonneg_left he hh.le).trans
    (by rw [mul_neg]; exact neg_le_neg (mul_le_mul_of_nonneg_right hb hδ.le))

theorem uniform (T : ℝ) (hx : x ∈ openLevels) :
    B x * ((G T).u x + cap d) ≤ 4*cap d/3 := by
  have hc : Continuous (fun l => height l (cap d) (G T) x) :=
    ((continuous_id'.pow 2).sub continuous_const).mul continuous_const
  have hl : Tendsto (fun l => height l (cap d) (G T) x) (𝓝[<] 1)
      (𝓝 (B x * ((G T).u x + cap d))) := by
    simpa only [height,parabola,one_pow,B] using
      (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT (abs_lt.mpr hx)] with l hle
  have hv : l ∈ levels := ⟨(abs_nonneg _).trans hle.1.le,hle.2⟩
  by_contra! he
  obtain ⟨p,hp,hp'⟩ := exists_between he
  exact hp'.not_ge (window_bound h hs hw hv hp T (abs_le.mp hle.1.le))

end Ceiling

end PeriodicFronts

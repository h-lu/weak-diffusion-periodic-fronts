module
public import Solutions.MovingJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Recovery of the centered slope in density levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {W : Window} {A : Sample d}

theorem artanh_smooth : ContDiffOn ℝ ∞ artanh openLevels := by
  have hr : ContDiffOn ℝ ∞ (fun y : ℝ => (1+y)/(1-y)) openLevels :=
    (contDiffOn_const.add contDiffOn_id).div (contDiffOn_const.sub contDiffOn_id)
      (fun _ hy => (sub_pos.mpr hy.2).ne')
  have hl := hr.log (fun y hy => (div_pos (by linarith only [hy.1]) (sub_pos.mpr hy.2)).ne')
  exact (contDiffOn_const.mul hl).congr (fun _ hy =>
    Real.artanh_eq_half_log (Ioo_subset_Icc_self hy))

theorem B_inverse_smooth : ContDiffOn ℝ ∞ (fun x => 1/B x) openLevels :=
  contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_id.pow 2)) (fun _ hy => (B_pos hy).ne')

theorem Plan.Sample.Legal.compact_deviation (h : A.Legal W) (hs : floorS d < sLow) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ g : ST, SmoothLimit openLevels (A.along j).deviation g := by
  obtain ⟨j,hj,f,hf⟩ := h.compact hs
  refine ⟨j,hj,fun t y => f t (artanh y)*(1/B y),?_⟩
  have he := hf.change isOpen_univ isOpen_Ioo artanh_smooth B_inverse_smooth (mapsTo_univ _ _)
  refine he.congr isOpen_Ioo ?_ (fun _ _ _ => rfl)
  intro i t y hy
  dsimp only
  rw [(h.along hj).deviation_eq,tanh_artanh hy]
  have hb := B_pos hy
  field_simp

end PeriodicFronts

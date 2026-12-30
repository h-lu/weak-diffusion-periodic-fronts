module
public import Solutions.PressurePenalty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Attainment of the maximum over states and pairs of density levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C w : ℝ}

def pressurePair (w : ℝ) (p : X d) (x y : ℝ) :=
  penalized 1 w p x + penalized (-1) w p y

def innerLevels (D w : ℝ) :=
  Icc (-1:ℝ) 1 ∩ {x : ℝ | w ≤ 4*D*arcWeight x}

theorem inner_compact (D w : ℝ) : IsCompact (innerLevels D w) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.mul arcWeight_cont))

theorem inner_open {D : ℝ} (hw : 0 < w) : innerLevels D w ⊆ openLevels := by
  intro y hy
  rcases closed_level_cases hy.1 with he|⟨_,he⟩
  · exact he
  have hu : w ≤ 4*D*arcWeight y := hy.2
  rw [arcWeight,he,Real.sqrt_zero,mul_zero] at hu
  exact False.elim (hw.not_ge hu)

theorem MiddleBox.joint_max (h : MiddleBox ε η K a b C) (hne : K.Nonempty)
    (hw : w ∈ Ioc 0 (b-a)) :
    ∃ p ∈ K, ∃ x ∈ openLevels, ∃ y ∈ openLevels,
      ∀ q ∈ K, ∀ u ∈ openLevels, ∀ v ∈ openLevels,
        pressurePair w q u v ≤ pressurePair w p x y := by
  let J := innerLevels (b-a) w
  let G := fun z : X d × ℝ × ℝ => pressurePair w z.1 z.2.1 z.2.2
  have hi : J ⊆ openLevels := inner_open hw.1
  have h₀ : arcWeight 0 = 1 := by norm_num [arcWeight,B]
  have hz : (0:ℝ) ∈ J := by
    refine ⟨by norm_num,?_⟩
    change w ≤ 4*(b-a)*arcWeight 0
    rw [h₀]
    linarith only [h.width,hw.2,hw.1]
  have hc : ContinuousOn G (K ×ˢ J ×ˢ J) := by
    refine ContinuousOn.add ((h.penalized_cont 1 w).comp
      (f := fun z : X d × ℝ × ℝ => (z.1,z.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousOn ?_)
      ((h.penalized_cont (-1) w).comp (f := fun z : X d × ℝ × ℝ => (z.1,z.2.2))
        (continuous_fst.prodMk continuous_snd.snd).continuousOn ?_)
    · exact fun _ hl => ⟨hl.1,hi hl.2.1⟩
    exact fun _ hl => ⟨hl.1,hi hl.2.2⟩
  have hk : IsCompact J := inner_compact _ _
  obtain ⟨q,hq⟩ := hne
  obtain ⟨⟨p,x,y⟩,⟨hp,hx,hy⟩,hm⟩ := (h.compact.prod (hk.prod hk)).exists_isMaxOn
    ⟨(q,0,0),hq,hz,hz⟩ hc
  refine ⟨p,hp,x,hi hx,y,hi hy,?_⟩
  have hl : -2*w ≤ pressurePair w p x y := by
    have hh : pressurePair w q 0 0 ≤ pressurePair w p x y :=
      hm (show (q,0,0) ∈ K ×ˢ J ×ˢ J from ⟨hq,hz,hz⟩)
    refine le_trans ?_ hh
    rw [pressurePair,penalized,penalized,h₀]
    linarith
  intro r hr u hu v hv
  have hb (z : ℝ) (hz : z ∈ openLevels) (hn : z ∉ J) : 4*(b-a) < w/arcWeight z :=
    (lt_div_iff₀ (arcWeight_pos hz)).mpr (lt_of_not_ge fun h' => hn
      ⟨Ioo_subset_Icc_self hz,h'⟩)
  have ha := (h.ratio_bounds h.bounds hr hu).2
  have hc' := (h.ratio_bounds h.bounds hr hv).1
  by_cases hu' : u ∈ J
  · by_cases hv' : v ∈ J
    · exact hm (show (r,u,v) ∈ K ×ˢ J ×ˢ J from ⟨hr,hu',hv'⟩)
    refine le_trans ?_ hl
    unfold pressurePair penalized
    linarith only [ha,hc',hb v hv hv',div_pos hw.1 (arcWeight_pos hu),hw.2,hw.1]
  refine le_trans ?_ hl
  unfold pressurePair penalized
  linarith only [ha,hc',hb u hu hu',div_pos hw.1 (arcWeight_pos hv),hw.2,hw.1]

end PeriodicFronts


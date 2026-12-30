module
public import Solutions.SampleRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior branch tracking on both legs of a physical turn
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {W : Window} {a b c r k ρ : ℝ}

theorem Plan.Turn.left_core (ht : Turn W ε η Y a b c) (hc : CompleteIn ε η K Y)
    (hε : 0 < ε) (hη : 0 < η) (hl : Slab K ρ)
    (hh : DoorSize r) (hf : FastBox ε η r) (hk : 0 < k) (hp : 20*ρ ≤ k*r)
    (hv : ∀ u, electric Y u ≤ -(1/10) → ∃ v, HasDerivAt (sensor Y) v u ∧ v ≤ -k)
    (ha : a+r ≤ t) (hb : t+2*r ≤ b) :
    electric Y t ≤ eL ∧ |R (electric Y t)-sensor Y t| ≤ 2*r := by
  obtain ⟨_,_,he,_,he',_,_,_,hj,_⟩ := ht
  have h := hc.leg_left hε hη hl a
  have hs (u : ℝ) : R eL-k*r ≤ sensor Y u :=
    (sub_le_sub_left hp sLow).trans (hl.sensor _ (hc.2 u).1).1
  have hh' (u : ℝ) (hu : u ∈ Icc (t-r/30) t) : electric Y u ≤ eL :=
    (h.before_fold hf hh.left hk (he.trans_lt field_numbers.2.1) he' hj hs hv
      (by linarith [hu.1,hh.pos]) (by linarith [hu.2])).le
  have hu : t-r/30 ≤ t := by linarith [hh.pos]
  exact ⟨hh' _ (right_mem_Icc.mpr hu),h.track_branch hf R_left.antitoneOn
    (by linarith [hh.pos]) hh' (fun u => hl.field _ (hc.2 u).1)⟩

theorem reverse_anti : AntitoneOn reverseR (Iic (-eR)) := by
  intro x hx y hy hxy
  change x ≤ -eR at hx
  change y ≤ -eR at hy
  have hx' : eR ≤ -x := by linarith
  have hy' : eR ≤ -y := by linarith
  exact neg_le_neg (R_right.antitoneOn hy' hx' (neg_le_neg hxy))

theorem Plan.Turn.right_core (ht : Turn W ε η Y a b c) (hc : CompleteIn ε η K Y)
    (hε : 0 < ε) (hη : 0 < η) (hl : Slab K ρ)
    (hh : DoorSize r) (hf : FastBox ε η r) (hk : 0 < k) (hp : 20*ρ ≤ k*r)
    (hv : ∀ u, 1/10 ≤ electric Y u → ∃ v, HasDerivAt (sensor Y) v u ∧ k ≤ v)
    (ha : b+r ≤ t) (hb : t+2*r ≤ c) :
    eR ≤ electric Y t ∧ |R (electric Y t)-sensor Y t| ≤ 2*r := by
  obtain ⟨_,_,_,_,he,_,he',_,_,hj,_⟩ := ht
  have h := hc.leg_right hε hη hl b
  have hs (u : ℝ) : reverseR (-eR)-k*r ≤ (-sensor Y) u := by
    simp only [reverseR,neg_neg,Pi.neg_apply]
    change -sHigh - k*r ≤ _
    have hsu : sensor Y u ≤ sHigh+20*ρ := (hl.sensor _ (hc.2 u).1).2
    linarith
  have hv' (u : ℝ) (hu : (-electric Y) u ≤ -(1/10)) :
      ∃ v, HasDerivAt (-sensor Y) v u ∧ v ≤ -k := by
    obtain ⟨v,hd,hp'⟩ := hv _ (neg_le_neg_iff.mp hu)
    exact ⟨_,hd.neg,neg_le_neg hp'⟩
  have hh' (u : ℝ) (hu : u ∈ Icc (t-r/30) t) : (-electric Y) u ≤ -eR :=
    (h.before_fold hf hh.right hk (neg_lt_neg (field_numbers.2.2.2.2.1.trans_eq he.symm))
      (congrArg Neg.neg he') (fun _ hx => neg_lt_neg (hj _ hx)) hs hv'
      (by linarith [hu.1,hh.pos]) (by linarith [hu.2])).le
  have hu : t-r/30 ≤ t := by linarith [hh.pos]
  refine ⟨neg_le_neg_iff.mp (hh' _ (right_mem_Icc.mpr hu)),?_⟩
  have hn (u : ℝ) : (-electric Y) u ∈ Icc (-2) 2 := by
    have ht' : electric Y u ∈ Icc (-2) 2 := hl.field _ (hc.2 u).1
    simp only [Pi.neg_apply,mem_Icc]
    constructor <;> linarith [ht'.1,ht'.2]
  simpa only [reverseR,Pi.neg_apply,neg_neg,neg_sub_neg,abs_sub_comm (sensor Y t)] using
    h.track_branch hf reverse_anti (by linarith [hh.pos]) hh' hn


namespace SampleLimit
variable {A : Sample d} {G : ℝ → Shape} {M : ℝ}

theorem core (h : SampleLimit A W k M G) (hs : floorS d < sLow) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ a b c, Turn W (A.ε i) (A.η i) (A.Y i) a b c →
    ∀ t, (a+δ ≤ t → t+δ ≤ b →
        electric (A.Y i) t ≤ eL ∧ |R (electric (A.Y i) t)-sensor (A.Y i) t| < δ) ∧
      (b+δ ≤ t → t+δ ≤ c →
        eR ≤ electric (A.Y i) t ∧ |R (electric (A.Y i) t)-sensor (A.Y i) t| < δ) := by
  obtain ⟨r,hr,hh⟩ := door_size (half_pos hδ)
  have hk := half_pos h.pos
  have hk' := ((h.readout 0).read _ low_band).cut.trans (B_le_one _)
  have hp : 0 < k/2*r/20 := div_pos (mul_pos hk hr.1) (by norm_num)
  have hp' : k/2*r/20 ≤ 1/2 := by
    linarith only [hh.small,mul_le_mul_of_nonneg_right hk' hr.1.le]
  filter_upwards [h.legal.slab hs hp hp',(fast_small hr.1).along h.legal.1,h.rates hs]
    with i hl hf hv a b c ht t
  obtain ⟨he,hη⟩ := h.legal.1.1 i
  have hc := (h.legal.2 i).1.2.1
  have hw : 20*(k/2*r/20) ≤ k/2*r := by linarith
  constructor
  · intro ha hb
    have hz := ht.left_core hc he hη hl hh hf hk hw
      (fun u hu => ⟨_,h.legal.obs_speed i u,(hv u).2.1 hu⟩)
      (t := t) (by linarith [hr.2]) (by linarith [hr.2])
    exact ⟨hz.1,hz.2.trans_lt (by linarith [hr.2])⟩
  intro ha hb
  have hz := ht.right_core hc he hη hl hh hf hk hw
    (fun u hu => ⟨_,h.legal.obs_speed i u,(hv u).2.2 hu⟩)
    (t := t) (by linarith [hr.2]) (by linarith [hr.2])
  exact ⟨hz.1,hz.2.trans_lt (by linarith [hr.2])⟩

end SampleLimit
end PeriodicFronts

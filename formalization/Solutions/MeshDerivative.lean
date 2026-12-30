module
public import Solutions.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transferring a derivative from successive samples on a shrinking time mesh
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {q₀ τ δ ρ : ℝ} {m : ℤ → ℝ} {g : ℝ → ℝ}

theorem secant_step {a b : ℝ} (ha : a < b) (he : dist (_root_.slope g a b) q₀ < δ) :
    |(g b-q₀*b)-(g a-q₀*a)| ≤ δ*(b-a) := by
  have hb := sub_pos.mpr ha
  rw [slope_def_field,Real.dist_eq,show (g b-g a)/(b-a)-q₀ =
    (g b-g a-q₀*(b-a))/(b-a) by field_simp,
    abs_div,abs_of_pos (sub_pos.mpr ha)] at he
  rw [show g b-q₀*b-(g a-q₀*a) = g b-g a-q₀*(b-a) by ring]
  exact ((div_lt_iff₀ (sub_pos.mpr ha)).mp he).le

theorem mesh_sum (hm : StrictMono m)
    (he : ∀ i : ℤ, dist (m i) τ < ρ → dist (_root_.slope g (m i) (m (i+1))) q₀ < δ)
    {a b : ℤ} (ha : dist (m a) τ < ρ) (hb : dist (m b) τ < ρ) (hab : a ≤ b) :
    |(g (m b)-q₀*m b)-(g (m a)-q₀*m a)| ≤ δ*|m b-m a| := by
  let v := fun i => g (m i)-q₀*m i
  rw [Real.dist_eq,abs_lt] at ha hb
  have hh (n : ℕ) (hn : a+n ≤ b) : |v (a+n)-v a| ≤ δ*(m (a+n)-m a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc] at hn ⊢
      have hi := ih (by omega)
      have ht : dist (m (a+n)) τ < ρ := by
        rw [Real.dist_eq,abs_lt]
        have hv := hm.monotone (show a ≤ a+n by omega)
        have hw := hm.monotone (show a+n ≤ b by omega)
        constructor <;> linarith only [ha.1,hb.2,hv,hw]
      have hj : |v (a+n+1)-v (a+n)| ≤ δ*(m (a+n+1)-m (a+n)) :=
        secant_step (hm (by omega)) (he _ ht)
      exact (abs_sub_le _ (v (a+n)) _).trans ((add_le_add hj hi).trans_eq (by ring))
  have hu := hh (b-a).toNat (by omega)
  rw [show a+((b-a).toNat:ℤ) = b by omega] at hu
  rw [abs_of_nonneg (sub_nonneg.mpr (hm.monotone hab))]
  exact hu

theorem mesh_bound (hm : StrictMono m)
    (he : ∀ i : ℤ, dist (m i) τ < ρ → dist (_root_.slope g (m i) (m (i+1))) q₀ < δ)
    {a b : ℤ} (ha : dist (m a) τ < ρ) (hb : dist (m b) τ < ρ) :
    |(g (m b)-q₀*m b)-(g (m a)-q₀*m a)| ≤ δ*|m b-m a| := by
  rcases le_total a b with h|h
  · exact mesh_sum hm he ha hb h
  rw [abs_sub_comm,abs_sub_comm (m b)]
  exact mesh_sum hm he hb ha h

structure TimeMesh (v : ℕ → ℤ → ℝ) (w : ℕ → ℝ) : Prop where
  zero : Tendsto w atTop (𝓝 0)
  step : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ j, v i (j+1)-v i j ∈ Icc a (w i)

namespace TimeMesh
variable {v : ℕ → ℤ → ℝ} {w : ℕ → ℝ} (h : TimeMesh v w)
include h

theorem inc (i : ℕ) : StrictMono (v i) := by
  obtain ⟨_,ha,hh⟩ := h.step i
  exact strictMono_int_of_lt_succ fun j => sub_pos.mp (ha.trans_le (hh j).1)

theorem bracket (i : ℕ) (t : ℝ) : ∃ j, t ∈ Ico (v i j) (v i (j+1)) := by
  obtain ⟨_,ha,hh⟩ := h.step i
  exact chain_bracket ha (fun j => (hh j).1) t

def index (h : TimeMesh v w) (i : ℕ) (t : ℝ) := (h.bracket i t).choose

theorem pick (i : ℕ) (j : ℤ) : h.index i (v i j) = j := by
  obtain ⟨ha,hb⟩ := (h.bracket i (v i j)).choose_spec
  exact le_antisymm ((h.inc i).le_iff_le.mp ha)
    (Int.lt_add_one_iff.mp ((h.inc i).lt_iff_lt.mp hb))

theorem close (i : ℕ) (t : ℝ) : dist (v i (h.index i t)) t ≤ w i := by
  obtain ⟨ha,hb⟩ := (h.bracket i t).choose_spec
  obtain ⟨_,_,hh⟩ := h.step i
  rw [index,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ha)]
  exact (sub_le_sub hb.le le_rfl).trans (hh _).2


theorem approx {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 τ)) :
    Tendsto (fun i => v (j i) (h.index (j i) (x i))) atTop (𝓝 τ) := by
  have ht := (h.zero.comp hj).add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [add_zero] at ht
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist_triangle _ (x i) _).trans (add_le_add (h.close _ _) le_rfl)) ht)

variable {F : ℕ → ℝ → ℝ}

theorem uniform_step (hu : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ b : ℕ → ℤ,
    Tendsto (fun i => v (j i) (b i)) atTop (𝓝 τ) →
      Tendsto (fun i => _root_.slope (F (j i)) (v (j i) (b i)) (v (j i) (b i+1)))
        atTop (𝓝 q₀)) (hd : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ b : ℤ, dist (v i b) τ < ρ →
      dist (_root_.slope (F i) (v i b) (v i (b+1))) q₀ < δ := by
  let L := fun (i : ℕ) (t : ℝ) =>
    _root_.slope (F i) (v i (h.index i t)) (v i (h.index i t+1))
  have hl : Tendsto (Function.uncurry L) (atTop ×ˢ 𝓝 τ) (𝓝 q₀) := by
    apply tendsto_iff_seq_tendsto.mpr
    exact fun x hx => hu _ hx.fst (fun i => h.index _ (x i).2) (h.approx hx.fst hx.snd)
  obtain ⟨_,hi,_,ht,he⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hl _ hd)
  obtain ⟨ρ,hρ,hr⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hi] with i hi' b hb
  simpa only [Function.uncurry,L,h.pick] using he hi' (hr hb)


theorem deriv (hc : ContinuousLimit univ F g)
    (hu : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ b : ℕ → ℤ,
    Tendsto (fun i => v (j i) (b i)) atTop (𝓝 τ) →
      Tendsto (fun i => _root_.slope (F (j i)) (v (j i) (b i)) (v (j i) (b i+1)))
        atTop (𝓝 q₀)) : HasDerivAt g q₀ τ := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨ρ,hρ,hr⟩ := h.uniform_step hu (half_pos hd)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ hρ)]
    with x hx hx'
  let z := fun i t => v i (h.index i t)
  have ha (t : ℝ) : Tendsto (fun i => z i t) atTop (𝓝 t) :=
    h.approx tendsto_id tendsto_const_nhds
  have hb (t : ℝ) : Tendsto (fun i => F i (z i t)-q₀*z i t) atTop (𝓝 (g t-q₀*t)) :=
    (hc.along (mem_univ _) tendsto_id (ha t)).sub ((ha t).const_mul q₀)
  have hh : |g x-q₀*x-(g τ-q₀*τ)| ≤ δ/2*|x-τ| := by
    apply le_of_tendsto_of_tendsto ((hb x).sub (hb τ)).abs
      (((ha x).sub (ha τ)).abs.const_mul (δ/2))
    filter_upwards [hr,(ha τ).eventually (Metric.ball_mem_nhds τ hρ),
      (ha x).eventually (Metric.isOpen_ball.mem_nhds hx')] with i hi h₁ h₂
    exact mesh_bound (h.inc i) hi (Metric.mem_ball.mp h₁) (Metric.mem_ball.mp h₂)
  have hx₀ : x-τ ≠ 0 := sub_ne_zero.mpr (show x ≠ τ from hx)
  rw [Real.dist_eq,slope_def_field,show (g x-g τ)/(x-τ)-q₀ =
    (g x-q₀*x-(g τ-q₀*τ))/(x-τ) by field_simp;ring,abs_div]
  exact ((div_le_iff₀ (abs_pos.mpr hx₀)).mpr hh).trans_lt (half_lt_self hd)

end TimeMesh
end PeriodicFronts

module
public import Solutions.ShortImpulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Limit of field derivatives at the terminal time in the real ambient topology
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone

def kick (q : D d) (r : ℝ) : D d :=
  ⟨WithLp.toLp 1 (q.val.fst,q.val.snd+r),q.property⟩

@[simp] theorem kick_zero (q : D d) : kick q 0 = q := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  exact Prod.ext rfl (add_zero _)

theorem kick_val (q : D d) (r : ℝ) : (kick q r).val = q.val+r • pure := by
  apply WithLp.ofLp_injective 1
  refine Prod.ext ?_ ?_ <;> simp [kick,pure]

variable (hε : 0 < ε) (hη : 0 < η)

def impulse (q : D d) (T s r : ℝ) : Ambient :=
  (evolveD hε hη (kick (evolveD hε hη q s) r) (T-s)).val

def responseAt (q : D d) (T s : ℝ) : Ambient := deriv (impulse hε hη q T s) 0

theorem residual_derivative {g : ℝ → Ambient} {v : Ambient} {c : ℝ}
    (hd : HasDerivAt g v 0)
    (hb : ∀ r : ℝ, |r| ≤ 1 → ‖g r - g 0 - r • pure‖ ≤ c * |r|) :
    dist v pure ≤ c := by
  apply le_of_tendsto (((hasDerivAt_iff_tendsto_slope.mp hd).dist
    (tendsto_const_nhds (x := pure))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) one_pos)] with r hr h₁
  have hr' : r ≠ 0 := hr
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h₁
  rw [slope_def_module,sub_zero,dist_eq_norm,
    show r⁻¹ • (g r - g 0) - pure = r⁻¹ • (g r - g 0 - r • pure) by
      rw [smul_sub _ (g r - g 0),inv_smul_smul₀ hr'],norm_smul,Real.norm_eq_abs,abs_inv]
  refine (mul_le_mul_of_nonneg_left (hb r h₁.le) (by positivity)).trans_eq ?_
  rw [mul_comm c,inv_mul_cancel_left₀ (abs_ne_zero.mpr hr')]

theorem terminal {q : D d} {T : ℝ} (ht : 0 < T)
    (hd : ∀ s ∈ Ioo (0:ℝ) T, DifferentiableAt ℝ (impulse hε hη q T s) 0) :
    Tendsto (responseAt hε hη q T) (𝓝[<] T) (𝓝 pure) := by
  let Q := ambientFlow hε hη q.val
  obtain ⟨C,hc,h₀,he⟩ := short_bound hε hη (show 0 ≤ ‖Q T‖+1 by positivity)
  have hq : ContinuousAt Q T := (ambientFlow_cont hε hη q.val).continuousAt
    (Ici_mem_nhds ht)
  have h₁ : ContinuousAt (fun s => C (T-s)) T :=
    hc.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have h₂ := h₁.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))
  rw [sub_self,h₀] at h₂
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₂)
  filter_upwards [Ioo_mem_nhdsLT ht,Ioo_mem_nhdsLT (sub_lt_self T one_pos),
    (hq.norm.tendsto.eventually_lt_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds]
    with s hs hs' hs₁
  apply residual_derivative (hd s hs).hasDerivAt
  intro r hr
  have hh := he (Q s) (le_of_lt hs₁) r hr (T-s)
    ⟨sub_nonneg.mpr hs.2.le,by linarith only [hs'.1]⟩
  unfold impulse
  rw [kick_zero]
  change ‖ambientFlow hε hη (kick (evolveD hε hη q s) r).val (T-s) -
    ambientFlow hε hη (Q s) (T-s) - r • pure‖ ≤ _
  rw [kick_val]
  exact hh

end FieldCone
end PeriodicFronts

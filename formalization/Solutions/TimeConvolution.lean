module
public import Solutions.BlendKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating histories on a fixed interval, including the singular lag
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

abbrev Tick := Icc (0:ℝ) 1
abbrev History := C(Tick, LiftSpace)
abbrev Sources := History × History
abbrev Response := Sources →L[ℝ] History
def tick (s : ℝ) : Tick := projIcc (0:ℝ) 1 zero_le_one s

theorem tick_cont : Continuous tick := continuous_projIcc (h := zero_le_one)

theorem tick_value {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (tick x : ℝ) = x := by
  rw [tick,projIcc_of_mem _ hx]

theorem tick_mul {u : ℝ} (t : Tick) (hu : u ∈ Ioo (0:ℝ) 1) :
    (tick (t*u) : ℝ) = t*u :=
  tick_value ⟨mul_nonneg t.property.1 hu.1.le,(mul_le_of_le_one_right t.property.1 hu.2.le).trans t.property.2⟩

local instance historyGroup : AddCommGroup History :=
  (inferInstance : NormedAddCommGroup History).toAddCommGroup

def freePath : L1 →L[ℝ] LiftSpace →L[ℝ] History :=
  LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := L1) (F := LiftSpace) (G := History)
    { toFun := fun k =>
        { toFun := fun z => ⟨fun s => blend s k z,(blend_fixed k z).comp continuous_subtype_val⟩
          map_add' := by
            intro z w
            ext1 t
            exact map_add (blend t k) z w
          map_smul' := by
            intro c z
            ext1 t
            exact map_smul (blend t k) c z }
      map_add' := by
        intro k l
        apply LinearMap.ext
        intro z
        ext1 t
        exact DFunLike.congr_fun (map_add (blend t) k l) z
      map_smul' := by
        intro c k
        apply LinearMap.ext
        intro z
        ext1 t
        exact DFunLike.congr_fun (map_smul (blend t) c k) z }
    1 (fun k z => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun s => blend_norm _ _ _)

theorem freePath_apply (k : L1) (z : LiftSpace) (t : Tick) :
    freePath k z t = blend t k z := rfl

structure Lag where
  scale : C(Tick,ℝ)
  factor : ℝ → ℝ
  int : IntegrableOn factor (Ioo 0 1)

namespace Lag

def regular : Lag :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩, fun _ => 1,integrableOn_const measure_Ioo_lt_top.ne⟩

def singular : Lag :=
  ⟨⟨fun t => √(t:ℝ),continuous_subtype_val.sqrt⟩,fun u => 1/√(1-u),singular_int zero_le_one⟩

variable (W : Lag) (k : L1) (v : History) (t : Tick)

def sample (u : ℝ) := blend ((t:ℝ)*(1-u)) k (v (tick (t*u)))

theorem sample_cont : Continuous (sample k v t) :=
  blend_cont _ (by fun_prop) (v.continuous.comp (tick_cont.comp (by fun_prop)))

theorem sample_norm (u : ℝ) : ‖sample k v t u‖ ≤ ‖k‖ * ‖v‖ :=
  (blend_norm _ _ _).trans (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _))

def integrand (u : ℝ) := W.factor u • sample k v t u

theorem integrable : IntegrableOn (W.integrand k v t) (Ioo 0 1) :=
  W.int.integrable.smul_bdd (‖k‖*‖v‖) (sample_cont _ _ _).aestronglyMeasurable
    (Eventually.of_forall (sample_norm _ _ _))

theorem point_bound (u : ℝ) :
    ‖W.integrand k v t u‖ ≤ |W.factor u| * (‖k‖ * ‖v‖) := by
  rw [integrand,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sample_norm _ _ _ _) (abs_nonneg _)

def collect := W.scale t • ∫ u in Ioo (0:ℝ) 1, W.integrand k v t u

theorem collect_cont : Continuous (W.collect k v) := by
  apply W.scale.continuous.smul
  refine continuous_iff_continuousAt.mpr fun a => ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := W.integrand k v)
    (f := W.integrand k v a) (fun u => |W.factor u| * (‖k‖*‖v‖))
    (Eventually.of_forall fun s => (W.integrable k v s).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall (W.point_bound k v s))
    (W.int.integrable.abs.mul_const _) (Eventually.of_forall fun u => ?_)
  have hc : Continuous (fun s : Tick => sample k v s u) :=
    blend_cont _ (by fun_prop) (v.continuous.comp (tick_cont.comp (by fun_prop)))
  exact (continuous_const (y := W.factor u) |>.smul hc).tendsto a

theorem collect_norm :
    ‖W.collect k v t‖ ≤ (‖W.scale‖ * ∫ u in Ioo (0:ℝ) 1, |W.factor u|) * ‖k‖ * ‖v‖ := by
  have hh := norm_integral_le_of_norm_le
    (W.int.integrable.abs.mul_const (‖k‖*‖v‖)) (Eventually.of_forall (W.point_bound k v t))
  rw [integral_mul_const] at hh
  rw [collect,norm_smul]
  refine (mul_le_mul (W.scale.norm_coe_le_norm t) hh (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  ring


def operator : L1 →L[ℝ] History →L[ℝ] History :=
  LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := L1) (F := History) (G := History)
    { toFun := fun K =>
        { toFun := fun V => ⟨W.collect K V,W.collect_cont K V⟩
          map_add' := by
            intro v w
            ext1 s
            change W.collect K (v+w) s = W.collect K v s + W.collect K w s
            unfold collect
            rw [← smul_add (W.scale s) (_ : LiftSpace) (_ : LiftSpace),
                ← integral_add (W.integrable K v s) (W.integrable K w s)]
            simp only [integrand,sample,ContinuousMap.add_apply,map_add,smul_add (W.factor _) (_ : LiftSpace) (_ : LiftSpace)]
          map_smul' := by
            intro c v
            ext1 s
            change W.collect K (c • v) s = c • W.collect K v s
            unfold collect
            rw [smul_comm c,← integral_smul c (_ : ℝ → LiftSpace)]
            simp only [integrand,sample,ContinuousMap.smul_apply,map_smul,smul_comm _ c] }
      map_add' := by
        intro k l
        ext1 V; ext1 s
        change W.collect (k+l) V s = W.collect k V s + W.collect l V s
        unfold collect
        rw [← smul_add (W.scale s) (_ : LiftSpace) (_ : LiftSpace),
                ← integral_add (W.integrable k V s) (W.integrable l V s)]
        simp only [integrand,sample,map_add,ContinuousLinearMap.add_apply,
          smul_add (W.factor _) (_ : LiftSpace) (_ : LiftSpace)]
      map_smul' := by
        intro c k
        ext1 V; ext1 s
        change W.collect (c • k) V s = c • W.collect k V s
        unfold collect
        rw [smul_comm c,← integral_smul c (_ : ℝ → LiftSpace)]
        simp only [integrand,sample,map_smul,ContinuousLinearMap.smul_apply,smul_comm _ c] }
    (‖W.scale‖ * ∫ u in Ioo (0:ℝ) 1, |W.factor u|)
    (fun k v => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => W.collect_norm k v t)

theorem operator_apply : W.operator k v t = W.collect k v t := rfl

theorem operator_matched (hv : ∀ r, v r ∈ matched) : W.operator k v t ∈ matched := by
  rw [operator_apply,collect]
  apply matched.smul_mem
  refine integral_matched (W.integrable k v t) (Eventually.of_forall fun u => ?_)
  exact matched.smul_mem _ (blend_matched _ _ (hv _))

theorem project {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (L : LiftSpace →L[ℝ] B) :
    L (W.operator k v t) = W.scale t • ∫ u in Ioo (0:ℝ) 1, W.factor u • L (sample k v t u) := by
  rw [operator_apply,collect,map_smul,← L.integral_comp_comm (W.integrable k v t)]
  simp only [integrand,map_smul]

end Lag

end FieldCone
end PeriodicFronts

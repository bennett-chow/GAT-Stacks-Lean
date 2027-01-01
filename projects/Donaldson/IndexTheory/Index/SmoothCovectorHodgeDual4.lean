import IndexTheory.Index.SmoothOneFormCovector4
import IndexTheory.Index.SmoothRealCodifferential4
import IndexTheory.Integration.VolumeDivergence
import IndexTheory.Geometry.SmoothMetricHodgeStarOdd
import Mathlib.Tactic.Linter

/-! Match the original minus-divergence codifferential with the owner's
geometric Hodge dual on the actual covector. In particular a closed Hodge dual
gives the actual smooth Coulomb equation, without replacing its definition. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothCovectorHodgeDual4
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.DifferentialForm
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexCotangent
open SmoothRealCovectorSharp4 SmoothRealCodifferential4 SmoothOneFormCovector4
open DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff BigOperators
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
  (o : ManifoldOrientation I M 4)

theorem hodgeDual_eq_interior_sharp (α : SmoothRealOneForm (I := I) (M := M)) :
    metricHodgeStarOneForm g o (ofCotangent (fun x => α x) α.contMDiff) =
      interiorProduct (sharpSection Q α) (metricVolumeForm g o) := by
  ext x v
  let p := Q.coframe (Q.indexAt x) x
  let b := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p
  have hb := metricCoframeBasis_inner (EuclideanSpace.basisFun (Fin 4) ℝ) g p
  rw [metricHodgeStarOneForm_apply_orthonormal g o _ x b hb]
  rw [interiorProduct_apply,metricVolumeForm_apply,sharpSection_apply]
  simp only [ofCotangent_apply,Matrix.cons_val_zero]
  change (∑ i, metricVolumeFormAt g o x (Fin.cons (b i) v) * α x (b i)) =
    ((metricVolumeFormAt g o x).curryLeft (metricCovectorSharp g x (α x))) v
  rw [metricCovectorSharp_eq_sum x (α x) p,map_sum]
  simp only [ContinuousAlternatingMap.sum_apply,map_smul,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hbi : b i = (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1) := by
    simp only [b,metricCoframeBasis,Module.Basis.map_apply,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    rfl
  rw [← hbi,ContinuousAlternatingMap.curryLeft_apply_apply]
  change metricVolumeFormAt g o x (Fin.cons (b i) v) * α x (b i) =
    α x (b i) * metricVolumeFormAt g o x (Fin.cons (b i) v)
  exact mul_comm _ _

variable [I.Boundaryless]

theorem exterior_hodgeDual_eq_negative_delta_volume
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    exteriorDerivative (metricHodgeStarOneForm g o
      (ofCotangent (fun y => α y) α.contMDiff)) x =
      (-delta0 Q α x) • metricVolumeFormAt g o x := by
  rw [hodgeDual_eq_interior_sharp Q o,
    exteriorDerivative_interiorProduct_metricVolumeForm_apply,
    delta0_eq_neg_divergence,neg_neg]

theorem delta_zero_of_hodgeDual_closed
    (α : SmoothRealOneForm (I := I) (M := M))
    (hα : exteriorDerivative (metricHodgeStarOneForm g o
      (ofCotangent (fun y => α y) α.contMDiff)) = 0) : delta0 Q α = 0 := by
  funext x
  obtain ⟨b,hb,hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  have h := congrArg (fun β : DifferentialForm I M 4 => β x b) hα
  rw [exterior_hodgeDual_eq_negative_delta_volume Q o,
    ContinuousAlternatingMap.smul_apply,metricVolumeFormAt_apply_basis g o x b hb hpos] at h
  change (-delta0 Q α x) * 1 = 0 at h
  change delta0 Q α x = 0
  simpa only [mul_one,neg_eq_zero] using h

theorem delta_toCovector_eq_zero (α : DifferentialForm I M 1)
    (hα : exteriorDerivative (metricHodgeStarOneForm g o α) = 0) :
    delta0 Q (toCovector α) = 0 := by
  apply delta_zero_of_hodgeDual_closed Q o
  rw [ofCotangent_toCovector]
  exact hα

end IndexTheory.Index.SmoothCovectorHodgeDual4
#lint- only unusedArguments simpNF checkType synTaut

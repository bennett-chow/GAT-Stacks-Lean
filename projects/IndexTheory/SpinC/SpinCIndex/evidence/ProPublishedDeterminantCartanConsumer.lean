import SpinCIndex.evidence.ProDeterminantCartanConsumer
import IndexTheory.Index.DeterminantCurvatureVariation4

/-! Identify Air's original determinant Cartan entry with the actual intrinsic
curvature form produced by Pro, in the same metric coframe and connection. -/

noncomputable section
open Bundle DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.Index.SmoothDPlus4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedDeterminantCartanConsumer
open ProDeterminantCoframeConsumer ProDeterminantCartanConsumer
open ProCocycleMatrixCurvatureConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))

local notation "A" => perturbedGeometricForms g q hm hq β
local notation "Rframe" => perturbedGeometricForms_regularity g q hm hq β

/-- The exact determinant-curvature comparison requested by the original
local coefficient calculation, for the actual perturbed connection. No
curvature comparison, index or heat formula is a premise. -/
theorem actualDeterminantCartan_metricFrame (j : ι) (x : M) (hx : x ∈ C.baseSet j)
    (a b : Fin 4) :
    let Bt := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)
    originalDeterminantCartan A j
      (fun y => ((q j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
      (fun y => ((q j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)) x =
        curvatureForm g q hm hq β x ![Bt a, Bt b] := by
  let X := fun y => ((q j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Y := fun y => ((q j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)
  let : CovariantDerivative.ContMDiffCovariantDerivative (A).determinantCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q Rframe
  have h := originalDeterminantIntrinsicCurvature_eq_cartan C A j
    (C.isOpen_baseSet j) (Set.Subset.refl _) hx X Y
    (hq j (EuclideanSpace.single a 1)) (hq j (EuclideanSpace.single b 1))
    (((Rframe).determinant_smooth j a).contMDiffAt ((C.isOpen_baseSet j).mem_nhds hx)
      |>.mdifferentiableAt (by simp))
    (((Rframe).determinant_smooth j b).contMDiffAt ((C.isOpen_baseSet j).mem_nhds hx)
      |>.mdifferentiableAt (by simp)) 1
  rw [perturbed_riemannOp g q hm hq β, map_smul,
    LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one, mul_one] at h
  dsimp only
  simp only [metricCoframeBasis_apply4]
  rw [curvatureForm_eq]
  change originalDeterminantCartan A j X Y x =
    determinantCurvatureValue C x (X x) (Y x) + imaginaryExterior β x ![X x, Y x]
  exact h.symm

#check @actualDeterminantCartan_metricFrame
#print axioms actualDeterminantCartan_metricFrame

end IndexTheory.SpinCIndex.ProPublishedDeterminantCartanConsumer

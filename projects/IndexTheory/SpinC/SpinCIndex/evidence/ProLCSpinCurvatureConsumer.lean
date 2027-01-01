import SpinCIndex.evidence.ProLCCartanCurvatureConsumer

/-! Both original chiral curvature actions for the actual Levi-Civita spin-c
connection factory. LC component identification and local differentiability
are derived. The SAME determinant-curvature equality and original global
connection smoothness remain explicit upstream inputs. -/

noncomputable section
open Bundle Manifold DifferentialGeometry Set
open DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProCocycleMatrixCurvatureConsumer
open IndexTheory.SpinCIndex.ProLCCartanCurvatureConsumer
open scoped Manifold ContDiff Topology Matrix
namespace IndexTheory.SpinCIndex.ProLCSpinCurvatureConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ y, MetricTangentCoframe g y)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))
  (α : ι → ∀ y : M, TangentSpace I y →L[ℝ] ℂ)
  (hαimag : ∀ i, ∀ y ∈ C.baseSet i, ∀ X : TangentSpace I y, star (α i y X) = -α i y X)
  (hαoverlap : ∀ i j, ∀ y ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I y,
    α j y X = α i y X - (spinCDeterminant (C.transition i j y) : ℂ)⁻¹ *
      mvfderiv I (fun z => (spinCDeterminant (C.transition i j z) : ℂ)) y X)
  (hαsmooth : ∀ (i : ι) (a : Fin 4), ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun y => α i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
    (C.baseSet i))

include hαsmooth

local notation "A" => leviCivitaSpinCConnectionForms g q hmatch hq α hαimag hαoverlap
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- The original positive intrinsic curvature has the actual LC finite spin
matrix on every ordered tangent pair. Only the SAME determinant curvature
entry match and original smooth-connection export remain geometric inputs. -/
theorem originalPositiveLCCurvature_ordered
    [CovariantDerivative.ContMDiffCovariantDerivative (A).positiveCovariantDerivative ∞]
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (F : SpinMatrix) (a b : Fin 4)
    (hF : originalDeterminantCartan A i
      (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
      (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)) x = F a b)
    (w : positiveSpinors) :
    let B := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q i x)
    positiveChartCoframe C i x
      (riemannOp (A).positiveCovariantDerivative x (B a) (B b)
        ((positiveChartCoframe C i x).symm w)) =
      positiveActionMatrixCLM
        (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g B) B) F a b) w := by
  let Rg := leviCivitaSpinCConnectionForms_regularity g q hmatch hq α hαimag hαoverlap hαsmooth
  let X : ∀ y, TangentSpace I y :=
    fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Y : ∀ y, TangentSpace I y :=
    fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)
  have hc := originalPositiveIntrinsicCurvature_matrix A i (C.isOpen_baseSet i)
    (fun _ h => h) hx X Y (Rg.frame_smooth i a) (Rg.frame_smooth i b)
    (((Rg.tangent_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp))
    (((Rg.tangent_smooth i b).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp))
    (((Rg.determinant_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp))
    (((Rg.determinant_smooth i b).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)) w
  have hm := originalCartanMatrix_eq_spinCurvatureOrdered A i X Y x _ F a b
    (originalLCTangentCartan_rotationCoordinates g q hmatch hq α hαimag hαoverlap i hx a b) hF
  rw [hm] at hc
  simpa only [metricCoframeBasis_apply4] using hc

#check @originalPositiveLCCurvature_ordered
#print axioms originalPositiveLCCurvature_ordered

/-- The original negative intrinsic curvature has the actual LC finite spin
matrix on every ordered tangent pair. Only the SAME determinant curvature
entry match and original smooth-connection export remain geometric inputs. -/
theorem originalNegativeLCCurvature_ordered
    [CovariantDerivative.ContMDiffCovariantDerivative (A).negativeCovariantDerivative ∞]
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (F : SpinMatrix) (a b : Fin 4)
    (hF : originalDeterminantCartan A i
      (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
      (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)) x = F a b)
    (w : negativeSpinors) :
    let B := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q i x)
    negativeChartCoframe C i x
      (riemannOp (A).negativeCovariantDerivative x (B a) (B b)
        ((negativeChartCoframe C i x).symm w)) =
      negativeActionMatrixCLM
        (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g B) B) F a b) w := by
  let Rg := leviCivitaSpinCConnectionForms_regularity g q hmatch hq α hαimag hαoverlap hαsmooth
  let X : ∀ y, TangentSpace I y :=
    fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Y : ∀ y, TangentSpace I y :=
    fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)
  have hc := originalNegativeIntrinsicCurvature_matrix A i (C.isOpen_baseSet i)
    (fun _ h => h) hx X Y (Rg.frame_smooth i a) (Rg.frame_smooth i b)
    (((Rg.tangent_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp))
    (((Rg.tangent_smooth i b).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp))
    (((Rg.determinant_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp))
    (((Rg.determinant_smooth i b).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)) w
  have hm := originalCartanMatrix_eq_spinCurvatureOrdered A i X Y x _ F a b
    (originalLCTangentCartan_rotationCoordinates g q hmatch hq α hαimag hαoverlap i hx a b) hF
  rw [hm] at hc
  simpa only [metricCoframeBasis_apply4] using hc

#check @originalNegativeLCCurvature_ordered
#print axioms originalNegativeLCCurvature_ordered

end IndexTheory.SpinCIndex.ProLCSpinCurvatureConsumer

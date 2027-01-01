import SpinCIndex.evidence.ProLocalLCDensityConsumer
import SpinCIndex.evidence.ProLocalOrientedDensityConsumer
import SpinCIndex.evidence.ProPatchedModelTraceConsumer

/-! The SAME selected original coefficient has the oriented characteristic
form density. The full LC local calculation is applied, not assumed. All
remaining Pro square-potential, determinant and orientation data are explicit. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProFramedSliceConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProLocalComplexCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalDiagonalColumnConsumer
open IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalModelCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalColumnFieldConsumer
open IndexTheory.SpinCIndex.ProLocalLaplacianConsumer
open IndexTheory.SpinCIndex.ProActualDensityTraceConsumer
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProPairedCoefficientConsumer
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionFieldConsumer
open IndexTheory.SpinCIndex.ProLocalCurvatureConsumer
open DifferentialGeometry.Geometry.Curvature
open IndexTheory.SpinCIndex.ProLocalIntrinsicJetConsumer
open IndexTheory.SpinCIndex.ProLocalNormalChartConsumer
open IndexTheory.SpinCIndex.ProLCSpinCurvatureConsumer
open IndexTheory.SpinCIndex.ProCocycleMatrixCurvatureConsumer
open IndexTheory.SpinCIndex.ProLocalIntrinsicCenterJetConsumer
open IndexTheory.SpinCIndex.ProLocalCanonicalDensityConsumer
open IndexTheory.SpinCIndex.ProLocalPotentialMatchConsumer
open IndexTheory.SpinCIndex.ProLocalPairCurvatureConsumer
namespace IndexTheory.SpinCIndex.ProPatchedLCDensityConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {ι : Type*} {C : SpinCCocycle4 I M ι}

variable
  (qGlobal : ι → ∀ y, MetricTangentCoframe g y)
  (hmatch : MatchesMetricCoframes (C := C) g qGlobal)
  (hq : ∀ j, ∀ u : Model4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((qGlobal j y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet j))
  (α : ι → ∀ y : M, TangentSpace I y →L[ℝ] ℂ)
  (hαimag : ∀ j, ∀ y ∈ C.baseSet j, ∀ X : TangentSpace I y, star (α j y X) = -α j y X)
  (hαoverlap : ∀ j k, ∀ y ∈ C.baseSet j ∩ C.baseSet k, ∀ X : TangentSpace I y,
    α k y X = α j y X - (spinCDeterminant (C.transition j k y) : ℂ)⁻¹ *
      mvfderiv I (fun z => (spinCDeterminant (C.transition j k z) : ℂ)) y X)
  (hαsmooth : ∀ (j : ι) (a : Fin 4), ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun y => α j y (((qGlobal j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
    (C.baseSet j))

include hαsmooth
local notation "A₀" => leviCivitaSpinCConnectionForms g qGlobal hmatch hq α hαimag hαoverlap
variable {c : M} (B : DiagonalInverseBranch g hEnorm c) {i : ι}

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

open IndexTheory.SpinCIndex.ProLocalLCDensityConsumer
open IndexTheory.SpinCIndex.ProLocalOrientedDensityConsumer
open IndexTheory.SpinCIndex.ProPatchedModelTraceConsumer
open IndexTheory.SpinCIndex.ProOriginalDiagonalPredicateConsumer
open DifferentialGeometry.DifferentialForm

/-- Pointwise original U2-to-form identification for ONE retained family.
The LC local calculation and its canonical-axis curvature contraction are
proved ingredients. No heat coefficient or index formula is a primary input. -/
theorem originalDiagonal_second_coefficient_eq_topFormDensity
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (qGlobal (C.indexAt c))
      (branches c) A₀ (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative (A₀).positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative (A₀).negativeCovariantDerivative ∞)
    (Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y)
    (hKp : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y)
    (hKn : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (Kn y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (horig : OriginalDiagonalFamilies g hEnorm A₀ (Kp := Kp) (Kn := Kn)
      qGlobal branches data Vcenter centers Up Un)
    (F : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (hKmatch : ∀ j, ∀ x ∈ C.baseSet j,
      originalChiralAlgebraBlock (-canonicalPairPotential Kp Kn j x) =
        (diracPotential (metricScalarAt g x) (TwoFormWedge4.coordinates (F x)
          (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)))).toEuclideanLin.toContinuousLinearMap)
    (hFcartan : ∀ j, ∀ x ∈ C.baseSet j, ∀ a b : Fin 4,
      let Bt := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)
      originalDeterminantCartan A₀ j
        (fun y => ((qGlobal j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
        (fun y => ((qGlobal j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)) x =
          F x ![Bt a, Bt b])
    (o : ManifoldOrientation I M 4) (cForm : DifferentialForm I M 2)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)) = 1)
    (hChern : ∀ x : M, ∀ w : Fin 2 → TangentSpace I x,
      F x w = -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (cForm x w : ℂ)) :
    ∀ x : M, ((4 * Real.pi)^2)⁻¹ * fiberSupertrace (Up 2) (Un 2) x =
      topFormDensity g o
        ((1 / 8 : ℝ) • wedge cForm cForm - (1 / 24 : ℝ) • metricPontryaginFourForm g) x := by
  intro x
  obtain ⟨c, _, hx, _, htrace⟩ := originalDiagonal_supertrace_eq_localModel g hEnorm A₀
    qGlobal branches data Vcenter centers Up Un hcovp hKp hcovn hKn horig x
  have hbase : x ∈ C.baseSet (C.indexAt c) := (data c).center_chart hx
  have hKglobal : ∀ y : M, ∃ s : ℝ, ∃ f : Fin 6 → ℂ,
      originalChiralAlgebraBlock (-canonicalPairPotential Kp Kn (C.indexAt y) y) =
        (diracPotential s f).toEuclideanLin.toContinuousLinearMap := by
    intro y
    exact ⟨metricScalarAt g y, _, hKmatch (C.indexAt y) y (C.mem_baseSet_at y)⟩
  have hlocal := localActualLCDensity g hEnorm qGlobal hmatch hq α hαimag hαoverlap
    hαsmooth (branches c) (data c) hcovp hcovn Kp hKp Kn hKn ⟨x, hx⟩ F
    (metricScalarAt g x) hKglobal (hKmatch (C.indexAt c) x hbase)
    (hFcartan (C.indexAt c) x hbase)
  rw [htrace 2]
  exact localActualDensity_to_topFormDensity (data c) hcovp hcovn Kp hKp Kn hKn
    ⟨x, hx⟩ F o cForm hlocal (hvol (C.indexAt c) x hbase) (hChern x)

#check @originalDiagonal_second_coefficient_eq_topFormDensity
#print axioms originalDiagonal_second_coefficient_eq_topFormDensity
end IndexTheory.SpinCIndex.ProPatchedLCDensityConsumer

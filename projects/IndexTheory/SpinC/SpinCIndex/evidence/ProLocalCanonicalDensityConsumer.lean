import IndexTheory.Index.SpinManifoldDiracSquare4
import SpinCIndex.evidence.ProLocalPotentialMatchConsumer
import SpinCIndex.evidence.ProLocalDirectionsConsumer
import SpinCIndex.evidence.ProCanonicalModelBasisConsumer
import SpinCIndex.evidence.ProLocalModelCoefficientConsumer
import SpinCIndex.evidence.ProLocalColumnFieldConsumer
import SpinCIndex.evidence.ProLocalLaplacianConsumer
import SpinCIndex.evidence.ProActualDensityTraceConsumer
import SpinCIndex.evidence.ProLocalLeadingCoefficientConsumer
import SpinCIndex.evidence.ProLocalComplexCoefficientConsumer
import SpinCIndex.evidence.ProLocalDiagonalColumnConsumer
import IndexTheory.SpinCIndex.FiberKernelTrace
import IndexTheory.SpinCIndex.ComplexOperatorRegularity
import SpinCIndex.evidence.ProLocalNativeCoefficientConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer
import IndexTheory.SpinCIndex.ComplexHeatCoefficient
import SpinCIndex.evidence.ProLocalChartConsumer
import SpinCIndex.evidence.ProLocalCoefficientDataConsumer
import IndexTheory.SpinCIndex.ExponentialCoefficientTransport
import IndexTheory.SpinCIndex.TransportCoefficientLocality
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! The actual original U2 density with canonical model axes and all local
orthonormal directions constructed. The transparent result predicate is
proved as an output; half-jet and full center matches remain explicit here. -/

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
open IndexTheory.SpinCIndex.ProLocalDensityConsumer
open IndexTheory.SpinCIndex.ProLocalPotentialMatchConsumer
open IndexTheory.SpinCIndex.ProLocalDirectionsConsumer
open IndexTheory.SpinCIndex.ProCanonicalModelBasisConsumer
namespace IndexTheory.SpinCIndex.ProLocalCanonicalDensityConsumer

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
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

private local instance : NormedSpace ℝ positiveSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.positiveCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedSpace ℝ negativeSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.negativeCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (positiveSpinors →L[ℂ] positiveSpinors) :=
  (inferInstance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (negativeSpinors →L[ℂ] negativeSpinors) :=
  (inferInstance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup OriginalChiralEndPair :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalChiralEndPair
    (inferInstance : NonUnitalNormedRing OriginalChiralEndPair)
private local instance : NormedSpace ℝ OriginalChiralEndPair :=
  NormedAlgebra.toNormedSpace OriginalChiralEndPair
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] OriginalChiralEndPair) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := OriginalChiralEndPair) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] OriginalChiralEndPair) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := OriginalChiralEndPair) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric
private local instance : IsContMDiffRiemannianBundle I 1 positiveSpinors C.positiveCore.Fiber := by
  infer_instance
private local instance : IsContMDiffRiemannianBundle I 1 negativeSpinors C.negativeCore.Fiber := by
  infer_instance

variable (d : OriginalLocalSpinorData g hEnorm q B A i)
  (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
  (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
  (Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y)
  (hKp : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
    (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
      (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
  (Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y)
  (hKn : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
    (fun y => (⟨y, (Kn y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
      (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
  (p : d.centerDomain)


/-- Transparent OUTPUT for the actual original second recursion coefficient
and the LC/determinant density in the same canonical tangent basis. -/
def LocalCanonicalDensityResult
    (F : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) : Prop :=
    let b := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q p)
    ((4 * Real.pi)^2)⁻¹ * chiralRealTrace
      (localPositiveModelCoefficient d hcovp hKp p 2 p,
       localNegativeModelCoefficient d hcovn hKn p 2 p) =
      -(ContinuousAlternatingMap.wedgeProduct (F p) (F p) (ContinuousLinearMap.mul ℝ ℂ) b).re /
        (32 * Real.pi^2) - metricPontryaginFourForm g p b / 24

/-- The SAME actual U2 in the canonical original tangent axes. All chart,
radial-frame, density, Laplacian and orthonormal-direction data are constructed.
Only the explicitly stated curvature half-jet and original full center matches
remain here; the LC specialization supplies the half-jet independently. -/
theorem localActualDensity_canonical_of_jet
    (Ω : Fin (Module.finrank ℝ Model4) → Fin (Module.finrank ℝ Model4) → OriginalChiralEndPair)
    (hjet : ∀ k j, fderiv ℝ (localPairedComplexColumnField d p) 0
      (originalModelBasis k) (originalModelBasis j) = (1 / 2 : ℝ) • Ω k j)
    (F : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) (scalar0 : ℝ)
    (hKglobal : ∀ x : M, ∃ s : ℝ, ∃ f : Fin 6 → ℂ,
      originalChiralAlgebraBlock (-canonicalPairPotential Kp Kn (C.indexAt x) x) =
        (diracPotential s f).toEuclideanLin.toContinuousLinearMap)
    (hKcenter : originalChiralAlgebraBlock (-canonicalPairPotential Kp Kn i p) =
      (diracPotential scalar0 (TwoFormWedge4.coordinates (F p)
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q p)))).toEuclideanLin.toContinuousLinearMap)
    (hΩ : ∀ j k : Fin 4,
      let b := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q p)
      originalChiralAlgebraBlock (Ω (originalModelIndex j) (originalModelIndex k)) =
        (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
          (fun a c => F p ![b a, b c]) j k).toEuclideanLin.toContinuousLinearMap) :
    LocalCanonicalDensityResult d hcovp hcovn Kp hKp Kn hKn p F := by
  unfold LocalCanonicalDensityResult
  have he : ∀ j k, inner ℝ (originalModelBasis j) (originalModelBasis k) =
      if j = k then 1 else 0 := originalModelBasis.inner_eq_ite
  obtain ⟨O, hO, hcO, Y, hYsmooth, hYorth, r, hr, hsrc, him, hβ, hβ0, _, hY0⟩ :=
    localFamilyChart_orthonormalDirections d p originalModelBasis he
  let b0 := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g
    (q (localFamilyChart d p 0))
  have hbY (j : Fin 4) : b0 j = Y (originalModelIndex j) (localFamilyChart d p 0) := by
    have hq0 := congrArg (fun x : M =>
      (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1) : Model4))
      (localFamilyChart_center d p).1
    have hy : (Y (originalModelIndex j) (localFamilyChart d p 0) : Model4) =
        ((q p).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1) := by
      simpa only [originalModelBasis_apply] using eq_of_heq (hY0 (originalModelIndex j))
    calc
      b0 j = ((q (localFamilyChart d p 0)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single j 1) := metricCoframeBasis_apply4 g _ j
      _ = Y (originalModelIndex j) (localFamilyChart d p 0) := by
        change @Eq Model4 _ _
        exact hq0.trans hy.symm
  have hK0 : originalChiralAlgebraBlock (-localPairPotential d Kp Kn p 0) =
      (diracPotential scalar0 (TwoFormWedge4.coordinates (F (localFamilyChart d p 0)) b0)).toEuclideanLin.toContinuousLinearMap := by
    rw [localPairPotential_center_eq_canonical]
    dsimp only [b0]
    rw [(localFamilyChart_center d p).1]
    exact hKcenter
  have hΩ0 (j k : Fin 4) : originalChiralAlgebraBlock (Ω (originalModelIndex j) (originalModelIndex k)) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b0) b0)
        (fun a c => F (localFamilyChart d p 0) ![b0 a, b0 c]) j k).toEuclideanLin.toContinuousLinearMap := by
    dsimp only [b0]
    rw [(localFamilyChart_center d p).1]
    exact hΩ j k
  have h := localActualDensity_of_center_matches d hcovp hcovn Kp hKp Kn hKn p
    originalModelBasis he Y Metric.isOpen_ball
    ((convex_ball 0 r).starConvex (Metric.mem_ball_self hr)) (Metric.mem_ball_self hr) hsrc
    (fun z hz => hYorth _ (him z hz))
    (fun z hz j => ((hYsmooth j).contMDiffAt (hO.mem_nhds (him z hz))).of_le (by simp))
    hβ hβ0 Ω hjet originalModelIndex b0 hbY (F (localFamilyChart d p 0)) scalar0
    (fun z _ => localPairPotential_trace_zero_of_canonical_matches d Kp Kn p hKglobal z)
    hK0 hΩ0
  dsimp only [b0] at h
  rw [(localFamilyChart_center d p).1] at h
  exact h

#check @LocalCanonicalDensityResult
#print LocalCanonicalDensityResult
#print axioms LocalCanonicalDensityResult
#check @localActualDensity_canonical_of_jet
#print axioms localActualDensity_canonical_of_jet
end IndexTheory.SpinCIndex.ProLocalCanonicalDensityConsumer

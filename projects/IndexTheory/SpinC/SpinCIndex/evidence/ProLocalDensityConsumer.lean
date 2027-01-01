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

/-! The actual native U2 coefficient on the retained original local family.
Normal chart, normalized density, radial gauge and center Laplacian inputs are
derived; half-jet and full center operator matches remain explicit here. -/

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
namespace IndexTheory.SpinCIndex.ProLocalDensityConsumer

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

/-- The SAME original heat potentials in the retained radial output frames. -/
def localPairPotential
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y)
    (Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y)
    (p : d.centerDomain) (z : Model4) : OriginalChiralEndPair :=
  ((localPositiveFrame d p (localFamilyChart d p z)).toContinuousLinearEquiv.conjContinuousAlgEquiv
      (Kp (localFamilyChart d p z)),
   (localNegativeFrame d p (localFamilyChart d p z)).toContinuousLinearEquiv.conjContinuousAlgEquiv
      (Kn (localFamilyChart d p z)))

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

variable
  (e : Fin (Module.finrank ℝ Model4) → Model4)
  (he : ∀ j k, inner ℝ (e j) (e k) = if j = k then 1 else 0)
  (Y : Fin (Module.finrank ℝ Model4) → ∀ y, TangentSpace I y)
  {U : Set Model4} (hU : IsOpen U) (hUstar : StarConvex ℝ 0 U)
  (hU₀ : (0 : Model4) ∈ U) (hUΦ : U ⊆ (localFamilyChart d p).source)
  (hY : ∀ z ∈ U, ∀ j k, g.inner (localFamilyChart d p z)
    (Y j (localFamilyChart d p z)) (Y k (localFamilyChart d p z)) = if j = k then 1 else 0)
  (hYdiff : ∀ z ∈ U, ∀ j, ContMDiffAt I (I.prod 𝓘(ℝ, Model4)) 1
    (T% (Y j)) (localFamilyChart d p z))
  (hβ : ∀ j, ContDiffOn ℝ 2 (pulledTangentDirection (localFamilyChart d p) (Y j)) U)
  (hβ₀ : ∀ j, pulledTangentDirection (localFamilyChart d p) (Y j) 0 = e j)

include he hU hUstar hU₀ hUΦ hY hYdiff hβ hβ₀

/-- Normalized U2 for the EXACT retained original recursion. Its normal chart,
normalized density, radial zero connection and center Laplacians are derived.
The remaining explicit intermediate inputs are the SAME curvature half-jet,
linear potential trace on a neighborhood and FULL center operator matches. -/
theorem localActualDensity_of_center_matches
    (Ω : Fin (Module.finrank ℝ Model4) → Fin (Module.finrank ℝ Model4) → OriginalChiralEndPair)
    (hjet : ∀ k j, fderiv ℝ (localPairedComplexColumnField d p) 0 (e k) (e j) =
      (1 / 2 : ℝ) • Ω k j)
    (r : Fin 4 ≃ Fin (Module.finrank ℝ Model4))
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I (localFamilyChart d p 0)))
    (hbY : ∀ j, b j = Y (r j) (localFamilyChart d p 0))
    (F : TangentSpace I (localFamilyChart d p 0) [⋀^Fin 2]→L[ℝ] ℂ) (scalar0 : ℝ)
    (hKtrace : ∀ z ∈ U, chiralRealTrace (localPairPotential d Kp Kn p z) = 0)
    (hKcenter : originalChiralAlgebraBlock (-localPairPotential d Kp Kn p 0) =
      (diracPotential scalar0 (TwoFormWedge4.coordinates F b)).toEuclideanLin.toContinuousLinearMap)
    (hΩ : ∀ j k, originalChiralAlgebraBlock (Ω (r j) (r k)) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        (fun a c => F ![b a, b c]) j k).toEuclideanLin.toContinuousLinearMap) :
    ((4 * Real.pi)^2)⁻¹ * chiralRealTrace
      (localPositiveModelCoefficient d hcovp hKp p 2 (localFamilyChart d p 0),
       localNegativeModelCoefficient d hcovn hKn p 2 (localFamilyChart d p 0)) =
      -(ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) b).re /
        (32 * Real.pi^2) - metricPontryaginFourForm g (localFamilyChart d p 0) b / 24 := by
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  have hJ := normalizedChartDensity_regular g (localFamilyChart d p) (localFamilyChart_center d p).2
  have hp := localPositiveFrame_chart_data d p
  have hn := localNegativeFrame_chart_data d p
  have h := originalActualDensity_of_potentialTrace A g hcovp hcovn Kp hKp Kn hKn
    (localFamilyChart d p) hstar hJ.2.2.1.contMDiffOn hJ.2.1
    (localPositiveFrame d p) hp.2.1 hp.1 (localNegativeFrame d p) hn.2.1 hn.1
    (localPositiveFrame_columns_smooth d p) (localNegativeFrame_columns_smooth d p)
    (localFamilyChart_center d p).2 hJ.1 e Y hU hUstar hU₀ hUΦ hY hYdiff hβ hβ₀
    (localPositiveFrame_center_laplacian d hcovp p e he)
    (localNegativeFrame_center_laplacian d hcovn p e he) Ω r b hbY F scalar0
  unfold OriginalActualDensityTraceStatement at h
  dsimp only at h
  exact h (localPairedComplexColumnField_zero d p hcovp hcovn) hjet hKtrace hKcenter hΩ

#check @localPairPotential
#print localPairPotential
#print axioms localPairPotential
#check @localActualDensity_of_center_matches
#print axioms localActualDensity_of_center_matches
end IndexTheory.SpinCIndex.ProLocalDensityConsumer

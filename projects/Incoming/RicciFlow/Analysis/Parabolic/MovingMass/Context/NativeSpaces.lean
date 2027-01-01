/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Context.CovectorMass
import RicciFlow.Analysis.Parabolic.MovingMass.Context.VectorMass
import RicciFlow.Analysis.Sobolev.VectorH1Core
import RicciFlow.Analysis.Parabolic.HilbertTriple.OriginalStatement
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
/-! Native full-zero-trace spaces and the actual physical realization to be produced.
These are SOURCE definitions/targets, not accepted analytic suppliers. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingHodge
open Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The existing tensor fiber, evaluated at the scalar unit and one tangent slot.
This general-I formula adapts the accepted complex-model conversion; it adds no carrier. -/
def nativeCovector (x : M) (T : TensorRSSpace 0 1 I x) : TangentSpace I x →L[ℝ] ℝ :=
  let e₀ := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).trans
    (continuousMultilinearCurryFin0 ℝ (TangentSpace I x) ℝ).toContinuousLinearEquiv
  let e₁ := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).trans
    (continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).toContinuousLinearEquiv
  e₁ (T (e₀.symm (1 : ℝ)))
/-- Physical covector represented by an existing compact tensor core element. -/
def nativeCoreCovector (h : SmoothRiemannianMetric I M)
    (v : SmoothCcTensor h 0 1) : CovectorField I M :=
  fun x => nativeCovector x (v.toSection x)
/-- Full componentwise zero trace: closure of compact interior cores in existing H¹. -/
def nativeH10 [I.Boundaryless] (h : SmoothRiemannianMetric I M) (Ω : Set M) (r s : ℕ) :
    Submodule ℝ (TensorH1Compl h r s) :=
  (Submodule.span ℝ {u | ∃ v : SmoothCcTensorH1 h r s,
    u = smoothToTensorH1Compl h r s v ∧
    closure {x | v.toCcTensor.toSection x ≠ 0} ⊆ Ω}).topologicalClosure
/-- Existing physical L² completion localized by compact interior cores. Equality with
all square-integrable measurable fields on Ω is a required produced theorem below. -/
def nativeDomainL2 (h : SmoothRiemannianMetric I M) (Ω : Set M) (r s : ℕ) :
    Submodule ℝ (TensorL2 r s h) :=
  (Submodule.span ℝ {u | ∃ v : SmoothCcTensor h r s,
    u = (v : TensorL2 r s h) ∧ closure {x | v.toSection x ≠ 0} ⊆ Ω}).topologicalClosure
/-- Raw measurable square-integrable data on the original physical domain; no boundary
compatibility, compact support or smoothness is required. -/
def CovectorL2Datum (h : SmoothRiemannianMetric I M) (Ω : Set M)
    (α : CovectorField I M) : Prop :=
  letI : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] ℝ)) := borel _
  AEMeasurable (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (α x))
    ((riemannianVolumeMeasure I M h).restrict Ω) ∧
  IntegrableOn (fun x => covPair h x (α x) (α x)) Ω (riemannianVolumeMeasure I M h)
/-- Actual physical identification, by all compact test pairings and the physical norm.
This is not an arbitrary isometry or a definition of all raw L² data as a closure. -/
def RepresentsCovector (h : SmoothRiemannianMetric I M) (Ω : Set M)
    (f : nativeDomainL2 h Ω 0 1) (α : CovectorField I M) : Prop :=
  CovectorL2Datum h Ω α ∧
  ‖f‖ ^ 2 = ∫ x in Ω, covPair h x (α x) (α x) ∂riemannianVolumeMeasure I M h ∧
  ∀ v : SmoothCcTensor h 0 1, closure {x | v.toSection x ≠ 0} ⊆ Ω →
    inner ℝ (f : TensorL2 0 1 h) (v : TensorL2 0 1 h) =
      ∫ x in Ω, covPair h x (α x) (nativeCoreCovector h v x)
        ∂riemannianVolumeMeasure I M h
/-- The literal restriction of the existing native H¹-to-L² map, produced with its
injectivity and dense range; these conclusions are not geometric data fields. -/
def IsNativeInclusion [I.Boundaryless] (h : SmoothRiemannianMetric I M) (Ω : Set M)
    (ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1) : Prop :=
  (∀ v, (ι v : TensorL2 0 1 h) = TensorH1ComplToTensorL2 h 0 1 v.val) ∧
  Function.Injective ι ∧ DenseRange ι
/-- First genuinely missing native bundle domain/trace producer. The physical L²
realization and the true V-H-V* theorem are outputs, including dimension zero. -/
def NativeReferenceDomainContract [I.Boundaryless] : Prop :=
  ∀ (h : SmoothRiemannianMetric I M) (Ω : Set M), IsOpen Ω → IsCompact (closure Ω) →
    (∃ ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1,
      IsNativeInclusion h Ω ι ∧
      FixedTripleTraceContract (nativeH10 h Ω 0 1) (nativeDomainL2 h Ω 0 1) ι) ∧
    (∀ α : CovectorField I M, CovectorL2Datum h Ω α →
      ∃! f : nativeDomainL2 h Ω 0 1, RepresentsCovector h Ω f α) ∧
    (∀ f : nativeDomainL2 h Ω 0 1, ∃ α, RepresentsCovector h Ω f α) ∧
    (∀ f α β, RepresentsCovector h Ω f α → RepresentsCovector h Ω f β →
      ∀ᵐ x ∂(riemannianVolumeMeasure I M h).restrict Ω, α x = β x)
/-- Actual moving physical mass represented on the fixed native L² space, with a
compatible H¹₀ multiplier and inverse. Compact coefficient estimates are outputs. -/
def CovectorMassMultiplierContract [I.Boundaryless] : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ (Ω : Set M), IsOpen Ω → IsCompact (closure Ω) →
  ∀ a b : ℝ, a < b → Icc a b ⊆ D.regular →
  ∀ ι : nativeH10 (S.base.metric a) Ω 0 1 →L[ℝ] nativeDomainL2 (S.base.metric a) Ω 0 1,
    IsNativeInclusion (S.base.metric a) Ω ι →
    let V := nativeH10 (S.base.metric a) Ω 0 1
    let W := nativeDomainL2 (S.base.metric a) Ω 0 1
    ∃ (A : ℝ → W ≃L[ℝ] W) (A₁ : ℝ → V ≃L[ℝ] V)
      (dA : ℝ → W →L[ℝ] W) (C : ℝ), 1 ≤ C ∧
      (∀ t ∈ Icc a b, ∀ v, ι (A₁ t v) = A t (ι v)) ∧
      (∀ t ∈ Icc a b,
        ‖(A t).toContinuousLinearMap‖ ≤ C ∧
        ‖(A t).symm.toContinuousLinearMap‖ ≤ C ∧
        ‖(A₁ t).toContinuousLinearMap‖ ≤ C ∧
        ‖(A₁ t).symm.toContinuousLinearMap‖ ≤ C ∧ ‖dA t‖ ≤ C) ∧
      (∀ t ∈ Icc a b, HasDerivAt (fun r => (A r).toContinuousLinearMap) (dA t) t) ∧
      (∀ t ∈ Icc a b, ∀ f g : W, inner ℝ (A t f) g = inner ℝ f (A t g)) ∧
      (∀ t ∈ Icc a b, ∀ f : W, C⁻¹ * ‖f‖^2 ≤ inner ℝ (A t f) f) ∧
      (∀ t ∈ Icc a b, ∀ u v : SmoothCcTensor (S.base.metric a) 0 1,
        closure {x | u.toSection x ≠ 0} ⊆ Ω → closure {x | v.toSection x ≠ 0} ⊆ Ω →
        ∀ f g : W, f.val = (u : TensorL2 0 1 (S.base.metric a)) →
          g.val = (v : TensorL2 0 1 (S.base.metric a)) →
          inner ℝ (A t f) g = covectorMass S Ω t
            (nativeCoreCovector (S.base.metric a) u) (nativeCoreCovector (S.base.metric a) v) ∧
          inner ℝ (dA t f) g = covectorMassDot S Ω t
            (nativeCoreCovector (S.base.metric a) u) (nativeCoreCovector (S.base.metric a) v))

/-- Distributional moving-mass equation against separated, genuinely compact spatial
and C¹ temporal tests. The endpoint term and minus mass derivative are literal. -/
def PhysicalCovectorWeakEquation
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D)
    (Ω : Set M) (a b : ℝ) (β : CovectorField I M) (u : ℝ → CovectorField I M) : Prop :=
  ∀ v : CovectorField I M, CompactSmoothCovector v → covectorSupport v ⊆ Ω →
  ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
    IntervalIntegrable (fun r => deriv η r * covectorMass S Ω r (u r) v) volume a b ∧
    IntervalIntegrable (fun r => η r *
      (covectorForm S Ω r (u r) v - covectorMassDot S Ω r (u r) v)) volume a b ∧
    -(∫ r in a..b, deriv η r * covectorMass S Ω r (u r) v) +
      (∫ r in a..b, η r * (covectorForm S Ω r (u r) v -
        covectorMassDot S Ω r (u r) v)) = η a * covectorMass S Ω a β v
/-- The full native finite-energy class is an OUTPUT of the geometric construction.
Reference dual derivative is genuinely in H⁻¹, not falsely assumed to lie in H¹. -/
structure FiniteCovectorPath
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (Ω : Set M) (a b : ℝ)
    (ι : nativeH10 (S.base.metric a) Ω 0 1 →L[ℝ]
      nativeDomainL2 (S.base.metric a) Ω 0 1)
    (β : CovectorField I M) where
  /-- The actual field on the original spatial carrier at each physical time. -/
  path : ℝ → CovectorField I M
  /-- The reference native H¹₀-valued square-integrable time class. -/
  native : timeL2 (nativeH10 (S.base.metric a) Ω 0 1) (b - a)
  /-- The representative in the original localized physical L² completion. -/
  strong : ℝ → nativeDomainL2 (S.base.metric a) Ω 0 1
  /-- The reference mass embedded in the native time-H¹ dual space. -/
  dualPath : timeH1 (nativeH10 (S.base.metric a) Ω 0 1 →L[ℝ] ℝ) (b - a)
  /-- Continuity on the complete closed reference time interval. -/
  continuous : ContinuousOn strong (Icc 0 (b - a))
  /-- Almost-everywhere agreement with the fixed native H¹-to-L² inclusion. -/
  native_agrees : strong =ᵐ[timeMeasure (b - a)] (fun t => ι (native t))
  /-- Almost-everywhere agreement with the original reference mass duality. -/
  dual_agrees : (fun t => referenceMassDual _ _ ι (strong t))
    =ᵐ[timeMeasure (b - a)] dualPath.toFun
  /-- Physical realization of the supplied initial covector datum. -/
  initial : RepresentsCovector (S.base.metric a) Ω (strong 0) β
  /-- Physical realization of the actual field at every reference time. -/
  physical : ∀ t ∈ Icc 0 (b - a),
    RepresentsCovector (S.base.metric a) Ω (strong t) (path (a + t))
  /-- The literal physical weak equation with its signed mass derivative. -/
  weak_equation : PhysicalCovectorWeakEquation S Ω a b β path
  /-- Positive times, including the lateral boundary, have full zero values. -/
  zero_lateral : ∀ r ∈ Ioc a b, ∀ x ∈ frontier Ω, path r x = 0
  /-- Native bundle smoothness on the original open spatial domain. -/
  spatial_smooth : ∀ r ∈ Ioc a b, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (path r x)) Ω
  /-- The actual covariant heat equation at every positive reference time. -/
  heat_equation : ∀ r ∈ Ioc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
    HasDerivAt (fun t => path t x v) (hodgeRhs (S.base.metric r) (path r) x v) r

/-- Raw vector data on the same physical slice, without lateral compatibility. -/
def VectorL2Datum (h : SmoothRiemannianMetric I M) (Ω : Set M)
    (v : VectorField I M) : Prop :=
  letI : MeasurableSpace (TangentBundle I M) := borel _
  AEMeasurable (fun x => (⟨x, v x⟩ : TangentBundle I M))
    ((riemannianVolumeMeasure I M h).restrict Ω) ∧
  IntegrableOn (fun x => h.inner x (v x) (v x)) Ω (riemannianVolumeMeasure I M h)
/-- Identification with the existing rank-(1,0) physical tensor completion. -/
def RepresentsVector (h : SmoothRiemannianMetric I M) (Ω : Set M)
    (f : nativeDomainL2 h Ω 1 0) (v : VectorField I M) : Prop :=
  VectorL2Datum h Ω v ∧
  ‖f‖ ^ 2 = ∫ x in Ω, h.inner x (v x) (v x) ∂riemannianVolumeMeasure I M h ∧
  ∀ w : SmoothCcTensor h 1 0, closure {x | w.toSection x ≠ 0} ⊆ Ω →
    inner ℝ (f : TensorL2 1 0 h) (w : TensorL2 1 0 h) =
      ∫ x in Ω, tensorInnerPointwise h 1 0 x
        (TensorRSSpace.toModel (interiorProduct 0 x (v x))) (w.toFun x)
        ∂riemannianVolumeMeasure I M h
/-- Literal vector H¹-to-L² restriction, independent of time-dependent musical maps. -/
def IsNativeVectorInclusion [I.Boundaryless] (h : SmoothRiemannianMetric I M) (Ω : Set M)
    (ι : nativeH10 h Ω 1 0 →L[ℝ] nativeDomainL2 h Ω 1 0) : Prop :=
  (∀ v, (ι v : TensorL2 1 0 h) = TensorH1ComplToTensorL2 h 1 0 v.val) ∧
  Function.Injective ι ∧ DenseRange ι
/-- The vector physical completion is also produced, including its full trace theorem. -/
def NativeVectorReferenceDomainContract [I.Boundaryless] : Prop :=
  ∀ (h : SmoothRiemannianMetric I M) (Ω : Set M), IsOpen Ω → IsCompact (closure Ω) →
    (∃ ι : nativeH10 h Ω 1 0 →L[ℝ] nativeDomainL2 h Ω 1 0,
      IsNativeVectorInclusion h Ω ι ∧
      FixedTripleTraceContract (nativeH10 h Ω 1 0) (nativeDomainL2 h Ω 1 0) ι) ∧
    (∀ v : VectorField I M, VectorL2Datum h Ω v →
      ∃! f : nativeDomainL2 h Ω 1 0, RepresentsVector h Ω f v) ∧
    (∀ f : nativeDomainL2 h Ω 1 0, ∃ v, RepresentsVector h Ω f v) ∧
    (∀ f v w, RepresentsVector h Ω f v → RepresentsVector h Ω f w →
      ∀ᵐ x ∂(riemannianVolumeMeasure I M h).restrict Ω, v x = w x)
/-- Reverse-clock weak equation with its actual positive scalar-volume potential. -/
def PhysicalVectorWeakEquation
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D)
    (Ω : Set M) (a b : ℝ) (v₀ : VectorField I M) (v : ℝ → VectorField I M) : Prop :=
  ∀ w : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    HasCompactSupport (w : VectorField I M) → tsupport (w : VectorField I M) ⊆ Ω →
  ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η (b - a) = 0 →
    IntervalIntegrable (fun τ => deriv η τ *
      reversedVectorMass S Ω b τ (v (b - τ)) w) volume 0 (b - a) ∧
    IntervalIntegrable (fun τ => η τ *
      (reversedVectorForm S Ω b τ (v (b - τ)) w -
        reversedVectorMassDot S Ω b τ (v (b - τ)) w)) volume 0 (b - a) ∧
    -(∫ τ in 0..(b - a), deriv η τ * reversedVectorMass S Ω b τ (v (b - τ)) w) +
      (∫ τ in 0..(b - a), η τ * (reversedVectorForm S Ω b τ (v (b - τ)) w -
        reversedVectorMassDot S Ω b τ (v (b - τ)) w)) =
          η 0 * reversedVectorMass S Ω b 0 v₀ w
/-- The actual reverse vector solution, with terminal reference metric and strong trace. -/
structure FiniteVectorPath
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D)
    (Ω : Set M) (a b : ℝ)
    (ι : nativeH10 (S.base.metric b) Ω 1 0 →L[ℝ]
      nativeDomainL2 (S.base.metric b) Ω 1 0)
    (v₀ : VectorField I M) where
  /-- The actual field on the original spatial carrier at each physical time. -/
  path : ℝ → VectorField I M
  /-- The reference native H¹₀-valued square-integrable time class. -/
  native : timeL2 (nativeH10 (S.base.metric b) Ω 1 0) (b - a)
  /-- The representative in the original localized physical L² completion. -/
  strong : ℝ → nativeDomainL2 (S.base.metric b) Ω 1 0
  /-- The reference mass embedded in the native time-H¹ dual space. -/
  dualPath : timeH1 (nativeH10 (S.base.metric b) Ω 1 0 →L[ℝ] ℝ) (b - a)
  /-- Continuity on the complete closed reference time interval. -/
  continuous : ContinuousOn strong (Icc 0 (b - a))
  /-- Almost-everywhere agreement with the fixed native H¹-to-L² inclusion. -/
  native_agrees : strong =ᵐ[timeMeasure (b - a)] (fun t => ι (native t))
  /-- Almost-everywhere agreement with the original reference mass duality. -/
  dual_agrees : (fun t => referenceMassDual _ _ ι (strong t))
    =ᵐ[timeMeasure (b - a)] dualPath.toFun
  /-- Physical realization of the supplied terminal vector datum. -/
  terminal : RepresentsVector (S.base.metric b) Ω (strong 0) v₀
  /-- Physical realization of the actual field at every reference time. -/
  physical : ∀ τ ∈ Icc 0 (b - a),
    RepresentsVector (S.base.metric b) Ω (strong τ) (path (b - τ))
  /-- The literal physical weak equation with its signed mass derivative. -/
  weak_equation : PhysicalVectorWeakEquation S Ω a b v₀ path
  /-- Full componentwise zero value along the original lateral boundary. -/
  zero_lateral : ∀ r ∈ Ico a b, ∀ x ∈ frontier Ω, path r x = 0
  /-- Native bundle smoothness on the original open spatial domain. -/
  spatial_smooth : ∀ r ∈ Ico a b, ContMDiffOn I I.tangent ∞
    (fun x => (⟨x, path r x⟩ : TangentBundle I M)) Ω
  /-- The actual covariant heat equation at every positive reference time. -/
  heat_equation : ∀ r ∈ Ico a b, ∀ x ∈ Ω,
    HasDerivAt (fun t => path t x)
      (-connLaplacianVector (S.base.metric r) (path r) x +
        ricciSharp (S.base.metric r) x (path r x) + S.scalar r x • path r x) r

end Pro.MovingHodge

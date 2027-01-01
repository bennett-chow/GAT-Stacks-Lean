/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJOriginalStatement

/-! Full genuine consumer obligations. This SOURCE-only file is unelaborated.
The unique import above will name the checked copy of OriginalContract.lean. -/
noncomputable section
open Bundle DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJOriginal
universe uE uM
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

section ComplexCovectorDefinition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The same original complex atlas supplies the real structure in this helper. -/
local instance consumerRealManifoldInstance : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
/-- The complex-valued covector associated to a real one has multiplication by i
exactly equal to the physical J action; the minus sign is intentional. -/
def complexCovector (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (asCovector α x) -
    Complex.I • Complex.ofRealCLM.comp
      ((asCovector α x).comp (ComplexManifold.canonicalRealTangentJ x))
end ComplexCovectorDefinition

/-- The literal squared physical frame norm on the flat complex plane.
This transparent abbreviation shares the repeated scalar-inference work. -/
def complexCovectorPlaneDensity (α : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1) (z : ℂ) : ℝ :=
  ‖complexCovector (E := ℂ) (M := ℂ) α z (1 : ℂ)‖ ^ 2 +
    ‖complexCovector (E := ℂ) (M := ℂ) α z Complex.I‖ ^ 2

/-- A genuine compact covector on the infinite-volume plane has positive Hodge
energy, nonzero J action and the literal core/completed energy equality. -/
def FlatCompactConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  ∃ (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : Core (E := ℂ) (M := ℂ) →ₗ[ℝ] Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (α : Core (E := ℂ) (M := ℂ)),
    PhysicalData B ∧ ActionContract g hg B C H ∧
    (∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = z.re • Complex.reCLM) ∧
    closure {z : ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ) 1 ∧
    deltaOne g α.val 0 = -1 ∧ derivativePair g α.val α.val 0 = 1 ∧
    0 < coreEnergy g α.val α.val ∧
    asCovector (C α).val (1 / 4 : ℂ) Complex.I = -(1 / 4 : ℝ) ∧
    Minimal.energy B (H (coreInclusion B α)) (H (coreInclusion B α)) =
      coreEnergy g α.val α.val ∧
    J0 g hg (oneL2 B α) = oneL2 B (C α)

/-- Round times flat, with two different Ricci eigenvalues and a nonconstant
compact mixed covector. Positive Hodge energy is produced from its actual delta. -/
def CurvedProductConsumer : Prop :=
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  let a : (ℂ × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  ∃ (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : Core (E := ℂ × ℂ) (M := ℂ × ℂ) →ₗ[ℝ] Core (E := ℂ × ℂ) (M := ℂ × ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (α : Core (E := ℂ × ℂ) (M := ℂ × ℂ)),
    PhysicalData B ∧ ActionContract g hg B C H ∧
    (∀ z : ℂ × ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z =
      (1 + z.1.re) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) ∧
    closure {z : ℂ × ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ × ℂ) 1 ∧
    CanonicalCovectorJOriginal.pair g (0 : ℂ × ℂ) a a = 5 / 4 ∧
    CanonicalCovectorJOriginal.ricciPair g (0 : ℂ × ℂ) a a = 1 / 4 ∧
    ¬ (∃ c : ℝ, ∀ v : ℂ × ℂ, ricciSharp g (0 : ℂ × ℂ) v = c • v) ∧
    deltaOne g α.val 0 = -(1 / 4 : ℝ) ∧
    derivativePair g α.val α.val 0 = 1 / 16 ∧ 0 < coreEnergy g α.val α.val ∧
    asCovector (C α).val (0 : ℂ × ℂ) (Complex.I, Complex.I) = -2 ∧
    Minimal.energy B (H (coreInclusion B α)) (H (coreInclusion B α)) =
      coreEnergy g α.val α.val

/-- The same nonzero flat compact form gives a literal complex-valued covector,
its physical mass and the Hermitian energy of the actual minimal Hodge domain. -/
def ComplexScalarConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  let cv := complexCovector (E := ℂ) (M := ℂ)
  ∃ (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : Core (E := ℂ) (M := ℂ) →ₗ[ℝ] Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (α : Core (E := ℂ) (M := ℂ)),
    PhysicalData B ∧ ActionContract g hg B C H ∧
    (∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = z.re • Complex.reCLM) ∧
    closure {z : ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ) 1 ∧
    0 < coreEnergy g α.val α.val ∧
    (∀ z : ℂ, (cv α.val z).comp (ComplexManifold.canonicalRealTangentJ z) =
      Complex.I • cv α.val z) ∧
    (∀ z : ℂ, cv (C α).val z = Complex.I • cv α.val z) ∧
    cv α.val (1 / 4 : ℂ) (1 : ℂ) = (1 / 4 : ℂ) ∧
    cv α.val (1 / 4 : ℂ) Complex.I = Complex.I / 4 ∧
    (∀ z : ℂ, complexCovectorPlaneDensity α.val z =
      2 * covectorPair g z (asCovector α.val z) (asCovector α.val z)) ∧
    Integrable (complexCovectorPlaneDensity α.val) (riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g) ∧
    (∫ z, complexCovectorPlaneDensity α.val z
      ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g) = 2 * ‖oneL2 B α‖ ^ 2 ∧
    complexEnergy B H (coreInclusion B α) (complexScale H Complex.I (coreInclusion B α)) =
      Complex.I * (coreEnergy g α.val α.val : ℂ)

/-- A compact scalar equal to |z|²/2 near zero fixes the dC sign on the same
minimal domain. No noncompact potential is incorrectly asserted to belong to L². -/
def DCCompactScalarConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  ∃ (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : Core (E := ℂ) (M := ℂ) →ₗ[ℝ] Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
    (α β : Core (E := ℂ) (M := ℂ)),
    PhysicalData B ∧ ActionContract g hg B C H ∧
    tsupport f ⊆ Metric.closedBall (0 : ℂ) 1 ∧
    (∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → f z = ‖z‖ ^ 2 / 2) ∧
    α.val = DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f) ∧
    β.val = ComplexManifold.canonicalDC f ∧ C α = (-2 : ℝ) • β ∧
    coreInclusion B β = (-(1 / 2) : ℝ) • H (coreInclusion B α) ∧
    asCovector β.val (1 / 4 : ℂ) Complex.I = 1 / 8 ∧
    0 < coreEnergy g α.val α.val ∧
    coreEnergy g β.val β.val = coreEnergy g α.val α.val / 4

/-- Inhabited complex rank zero uses the actual joint graph, not an H1 substitute. -/
def ZeroDimensionConsumer : Prop :=
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  Nonempty E ∧ ∃ hg : CanonicalCovectorJOriginal.IsKahler g,
    NativeContract g hg ∧ ConditionalRealization g hg ∧
    (∀ (B : CoreMaps g), PhysicalData B → ∀ u : graphDomain B, u = 0) ∧
    (∀ a : CovectorL2 g, a = 0) ∧ Subsingleton (CanonicalCovectorJOriginal.PhysicalL2 g)

/-- The empty original manifold over a positive-dimensional model is separate. -/
def EmptyConsumer : Prop :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  IsEmpty Empty ∧ ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty)
    (hg : CanonicalCovectorJOriginal.IsKahler g),
    NativeContract g hg ∧ ConditionalRealization g hg ∧
    (∀ B : CoreMaps g, PhysicalData B → ∀ u : graphDomain B, u = 0) ∧
    (∀ a : CovectorL2 g, a = 0) ∧ Subsingleton (CanonicalCovectorJOriginal.PhysicalL2 g)

/-- All six models are obligations, with no supplied energy or cutoff conclusion. -/
def ConsumerContract : Prop :=
  FlatCompactConsumer ∧ CurvedProductConsumer ∧ ComplexScalarConsumer ∧
    DCCompactScalarConsumer ∧ ZeroDimensionConsumer ∧ EmptyConsumer

/-- The complete original family contains every geometric and consumer clause. -/
def FullContract : Prop := GeometricFamily.{uE,uM} ∧ ConsumerContract
end DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJOriginal

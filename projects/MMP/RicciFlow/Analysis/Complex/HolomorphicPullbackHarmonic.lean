/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianSectionCapacity
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Complex.ManifoldDc
import RicciFlow.Geometry.Operator.CovectorHodgeIdentification
import DifferentialGeometry.Tensor.Exterior.Descent
import RicciFlow.Analysis.Sobolev.PhysicalPoincarePrimitive
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import DifferentialGeometry.Geometry.Metric.Euclidean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DifferentialGeometry.Geometry.Operator.DivergenceNaturality
import DifferentialGeometry.Geometry.Metric.Quotient

/-! Holomorphic pullbacks: original torus geometry, physical harmonic forms,
metric-comparison bounds and conditional supplied-primitive approximation.
The exact original/native contracts and genuine models are retained below. -/

-- BEGIN HarmonicDefinitions
-- Input SHA256 25a4e64ce3038c04b9252d9b7a3a2553a4dd1995e02819526551a01d84dfeeed
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Statement definitions only. The two unproved descent obligations are proof
fields of `DescentData`. CompleteNativeFamily PRODUCES this packet; it is never
an extra geometric premise. This permits the literal DG descend construction
in statements without running the unapproved candidate target proofs.
-/

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicDefinitionsInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT

section RealPrimitive
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The original complex norm viewed as a real norm for scalar primitives. -/
local instance realPrimitiveRealNormedSpace : NormedSpace ℝ E :=
  NormedSpace.restrictScalars ℝ ℂ E
/-- Real smooth structure induced by the original complex source atlas. -/
local instance realPrimitiveRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold

/-- Actual real coordinate, using the existing continuous linear map. -/
def realCoordinate : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ :=
  ⟨Complex.re, Complex.reCLM.contMDiff⟩

/-- The actual real part; smoothness uses the existing scalar restriction theorem. -/
def realPrimitive (h : M → ℂ) (hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  realCoordinate.comp ⟨h, contMDiffOn_univ.mp
    (ComplexDifferential.GlobalHermitianSectionCapacity.contMDiffOn_restrict_scalars
      hh.contMDiffOn)⟩
end RealPrimitive

section Torus
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
/-- The original covering norm viewed over the reals. -/
local instance torusRealNormedSpace : NormedSpace ℝ F :=
  NormedSpace.restrictScalars ℝ ℂ F
/-- Real smooth structure induced by the original complex torus atlas. -/
local instance torusRealManifold : IsManifold 𝓘(ℝ, F) ∞ T :=
  ComplexManifold.realIsManifold

/-- Uniformization of the original compact complex torus, with no metric premise. -/
structure TorusUniformization where
  /-- The original additive covering map. -/
  projection : F →+ T
  /-- Every torus point has an actual covering lift. -/
  surjective : Function.Surjective projection
  /-- The covering map is a complex local diffeomorphism. -/
  localBiholomorph : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ projection

namespace TorusUniformization
variable (U : TorusUniformization (F := F) (T := T))

/-- A lift chosen using the original covering surjectivity. -/
def liftPoint (y : T) : F := (U.surjective y).choose

/-- Actual local complex inverse. -/
def inverseChart (z : F) : PartialDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, F) T F ∞ :=
  (U.localBiholomorph z).localInverse

/-- The exact complex coefficient transported along the covering derivative. -/
def theta (ℓ : F →L[ℂ] ℂ) (y : T) : TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ :=
  (U.surjective y).choose_spec ▸
    ℓ.comp (U.localBiholomorph.mfderivToContinuousLinearEquiv (by simp)
      (U.liftPoint y)).symm.toContinuousLinearMap
end TorusUniformization

/-- The original linear real primitive on the universal covering space. -/
def linearRealPrimitive (ℓ : F →L[ℂ] ℂ) : C^∞⟮𝓘(ℝ, F), F; ℝ⟯ :=
  realPrimitive ℓ ℓ.contMDiff

/-- Its actual differential in the existing smooth-form carrier. -/
def linearRealForm (ℓ : F →L[ℂ] ℂ) : DifferentialForm 𝓘(ℝ, F) F 1 :=
  dFunction (linearRealPrimitive ℓ)

/-- Proof-only construction obligations, all produced by the complete family.
The packet has no freely chosen geometric object, metric or bound. -/
structure DescentData (U : TorusUniformization (F := F) (T := T)) : Prop where
  /-- Required realification of the given complex covering. -/
  realLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ U.projection
  /-- Exact deck-independence equation for every original linear real form. -/
  linearDescent : ∀ (ℓ : F →L[ℂ] ℂ) (x y : F) (h : U.projection x = U.projection y),
    h ▸ (linearRealForm ℓ x).compContinuousLinearMap
      (realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
      (linearRealForm ℓ y).compContinuousLinearMap
        (realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap

/-- Exactly the existing DG descent, with its proof obligations exposed. -/
def torusRealForm (U : TorusUniformization (F := F) (T := T)) (D : DescentData U)
    (ℓ : F →L[ℂ] ℂ) : DifferentialForm 𝓘(ℝ, F) T 1 :=
  DifferentialForm.descend (linearRealForm ℓ) D.realLocalDiffeomorph U.surjective
    (D.linearDescent ℓ)

/-- The original real inverse-derivative norm, not a replacement target metric. -/
def TorusUniformization.flatNormSq (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (y : T) (v : TangentSpace 𝓘(ℝ, F) y) : ℝ :=
  ‖((U.surjective y).choose_spec ▸
    D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
      (U.liftPoint y)).symm v‖ ^ 2
end Torus
end HolomorphicPullbackHarmonic

end HarmonicDefinitionsInput

-- BEGIN HarmonicNative
-- Input SHA256 d1f67b0df9450518974953984f6ea00023a485c8a64a9af12b809dce2c31e0db
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Full original and native propositions. D contains only pending proofs for
the literal construction; CompleteNativeFamily existentially produces D and
all six contracts. No target theorem or candidate proof is executed here. -/

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicNativeInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Literal real pullback in the original smooth-form carrier. -/
def gamma (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (ℓ : F →L[ℂ] ℂ)
    (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    DifferentialForm 𝓘(ℝ, E) M 1 :=
  DifferentialForm.pullback f (contMDiffOn_univ.mp
    (ComplexDifferential.GlobalHermitianSectionCapacity.contMDiffOn_restrict_scalars
      hf.contMDiffOn)) (torusRealForm U D ℓ)

/-- The original translation-invariant holomorphic one-form, expressed by its
constant complex coefficient on the supplied genuine torus uniformization.
This is a whole covector equation, not merely equality of selected evaluations. -/
def UniformizedOneForm (U : TorusUniformization (F := F) (T := T)) (ℓ : F →L[ℂ] ℂ)
    (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ) : Prop :=
  ∀ z : F, (θ (U.projection z)).comp
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection z) = ℓ

/-- Output includes holomorphicity of the actual cotangent section. -/
def HolomorphicCovector (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ) : Prop :=
  ContMDiff 𝓘(ℂ, F) (𝓘(ℂ, F).prod 𝓘(ℂ, F →L[ℂ] ℂ)) ∞
    (fun y => (⟨y, θ y⟩ : TotalSpace (F →L[ℂ] ℂ)
      (fun y : T => TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ)))

/-- The original covector section is invariant under actual torus translations. -/
def TranslationInvariant (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ) : Prop :=
  ∀ a y : T, (θ (a + y)).comp
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun z : T => a + z) y) = θ y

/-- Local primitives live on actual open subsets; no extension to all of M is assumed. -/
def LocalPrimitiveOutput (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ x : M, ∃ O : TopologicalSpace.Opens M, x ∈ O ∧
    ∃ h : O → ℂ, ∃ hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h,
      DifferentialForm.pullback (fun y : O => (y : M)) (contMDiff_subtype_val)
        α = dFunction (realPrimitive h hh) ∧
      DifferentialForm.exteriorDerivative
        (ComplexManifold.canonicalDC (realPrimitive h hh)) = 0 ∧
      (∀ y : O, asCovector (ComplexManifold.canonicalDC (realPrimitive h hh)) y =
        ComplexManifold.canonicalDCCovector (realPrimitive h hh) y)

/-- Every original Kähler metric is quantified after the form, with no volume premise. -/
def HarmonicOutput (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  DifferentialForm.exteriorDerivative α = 0 ∧
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M,
    ComplexDifferential.CanonicalKahler.Hermitian g →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    (∀ x, deltaOne g α x = 0) ∧ (∀ x, hodgeHeat g α x = 0) ∧
    (∀ x, connLaplacianOneForm g (asCovector α) x = ricciAction g α x)

/-- Actual tensor comparison f* h_flat ≤ C g. This is a geometric comparison,
not a premise asserting bounded map energy or a bound on the desired form. -/
def MetricComparison (U : TorusUniformization (F := F) (T := T)) (D : DescentData U)
    (f : M → T) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ) : Prop :=
  ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
    U.flatNormSq D (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) ≤ C * g.inner x v v

/-- A dimension-explicit bound suffices; no optimal constant is claimed. -/
def physicalBoundConstant (ℓ : F →L[ℂ] ℂ) (C : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) * ‖ℓ‖ ^ 2 * C

/-- The same physical one-form satisfies the explicit tensor-comparison bound. -/
def BoundOutput (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (ℓ : F →L[ℂ] ℂ)
    (f : M → T) (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ), 0 ≤ C →
    MetricComparison U D f g C → ∀ x, normSq g α x ≤ physicalBoundConstant (E := E) ℓ C

/-- Physical L² is the square integrability of the ORIGINAL metric dual length.
There is no assertion about a minimal closed form domain or a Friedrichs realization. -/
def FiniteVolumeOutput [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (_ℓ : F →L[ℂ] ℂ)
    (f : M → T) (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ), 0 ≤ C →
    MetricComparison U D f g C →
    riemannianVolumeMeasure 𝓘(ℝ, E) M g univ < (⊤ : ENNReal) →
    MemLp (fun x => PengPhysicalPoincarePrimitive.covectorLength g x (asCovector α x))
      2 (riemannianVolumeMeasure 𝓘(ℝ, E) M g)

/-- Complete native target geometry, including independence of the chosen lift.
The flat metric and the holomorphic form are OUTPUTS, not assumed estimates. -/
def TargetContract (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  (∀ a : T, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (fun y : T => a + y)) ∧
  (∀ ℓ : F →L[ℂ] ℂ, UniformizedOneForm U ℓ (U.theta ℓ) ∧
    HolomorphicCovector (U.theta ℓ) ∧ TranslationInvariant (U.theta ℓ) ∧
    (∀ y v, torusRealForm U D ℓ y ![v] = (U.theta ℓ y v).re)) ∧
  (∀ z : F, ∀ v : F,
    U.flatNormSq D (U.projection z)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z v) = ‖v‖ ^ 2) ∧
  (∃ h : SmoothRiemannianMetric 𝓘(ℝ, F) T,
    ComplexDifferential.CanonicalKahler.Hermitian h ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm h) = 0 ∧
    (∀ y v, h.inner y v v = U.flatNormSq D y v))

/-- Full native family for the constructed physical gamma. -/
def NativeContract [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  TargetContract U D ∧ ∀ (ℓ : F →L[ℂ] ℂ) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f),
    LocalPrimitiveOutput (gamma U D ℓ f hf) ∧ HarmonicOutput (gamma U D ℓ f hf) ∧
    BoundOutput U D ℓ f (gamma U D ℓ f hf) ∧ FiniteVolumeOutput U D ℓ f (gamma U D ℓ f hf)

/-- Original family: the supplied holomorphic covector has its literal constant
covering coefficient. The whole real form, local primitives and metric results
are produced without replacing the manifold, map, theta, J or volume. -/
def OriginalContract [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  ∀ (ℓ : F →L[ℂ] ℂ)
    (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ), UniformizedOneForm U ℓ θ →
    ∀ (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f),
    ∃ α : DifferentialForm 𝓘(ℝ, E) M 1,
      (∀ x v, α x ![v] = (θ (f x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x v)).re) ∧
      α = gamma U D ℓ f hf ∧ LocalPrimitiveOutput α ∧ HarmonicOutput α ∧
      BoundOutput U D ℓ f α ∧ FiniteVolumeOutput U D ℓ f α

/-- Consumer is conditional on an ALREADY supplied global cohomological
decomposition and the separate scalar geometric premises. It cannot create it. -/
def DecompositionConsumer [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  NativeContract (E := E) (M := M) U D →
  ∀ (ℓ : F →L[ℂ] ℂ) (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ),
    0 ≤ C → MetricComparison U D f g C →
    PengPhysicalPoincarePrimitive.NativeContract g →
    PengPhysicalPoincarePrimitive.GeometricPremises g →
    ∀ (u : M → ℝ) (G : ∀ x : M, TangentSpace 𝓘(ℝ, E) x),
      PengPhysicalPoincarePrimitive.LocalWeakPair g u G →
      PengPhysicalPoincarePrimitive.FiniteGradientEnergy g G →
      let α := fun x => asCovector (gamma U D ℓ f hf) x + g.inner x (G x)
      MemLp (fun x => PengPhysicalPoincarePrimitive.covectorLength g x (α x)) 2
        (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      ∃ (v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (αn : ℕ → DifferentialForm 𝓘(ℝ, E) M 1),
        (∀ n, HasCompactSupport (v n : M → ℝ)) ∧
        (∀ n, αn n = gamma U D ℓ f hf + dFunction (v n)) ∧
        (∀ n, DifferentialForm.exteriorDerivative (αn n) = 0) ∧
        Tendsto (fun n => eLpNorm
          (fun x => PengPhysicalPoincarePrimitive.covectorLength g x
            (asCovector (αn n) x - α x)) 2 (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
          atTop (𝓝 0)

end HolomorphicPullbackHarmonic

end HarmonicNativeInput

-- BEGIN HarmonicOriginal
-- Input SHA256 64671a7d5b40d8f90118298d28fe7e02252ed990d05f5119b1d24edb7af7653a
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Literal independent original-spelling propositions. D contains only pending proofs for
the literal construction; CompleteNativeFamily existentially produces D and
all six contracts. No target theorem or candidate proof is executed here. -/

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicOriginalInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.OriginalStatements
open HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Literal real pullback in the original smooth-form carrier. -/
def gamma (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (ℓ : F →L[ℂ] ℂ)
    (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    DifferentialForm 𝓘(ℝ, E) M 1 :=
  DifferentialForm.pullback f (contMDiffOn_univ.mp
    (ComplexDifferential.GlobalHermitianSectionCapacity.contMDiffOn_restrict_scalars
      hf.contMDiffOn)) (torusRealForm U D ℓ)

/-- The original translation-invariant holomorphic one-form, expressed by its
constant complex coefficient on the supplied genuine torus uniformization.
This is a whole covector equation, not merely equality of selected evaluations. -/
def UniformizedOneForm (U : TorusUniformization (F := F) (T := T)) (ℓ : F →L[ℂ] ℂ)
    (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ) : Prop :=
  ∀ z : F, (θ (U.projection z)).comp
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection z) = ℓ

/-- Output includes holomorphicity of the actual cotangent section. -/
def HolomorphicCovector (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ) : Prop :=
  ContMDiff 𝓘(ℂ, F) (𝓘(ℂ, F).prod 𝓘(ℂ, F →L[ℂ] ℂ)) ∞
    (fun y => (⟨y, θ y⟩ : TotalSpace (F →L[ℂ] ℂ)
      (fun y : T => TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ)))

/-- The original covector section is invariant under actual torus translations. -/
def TranslationInvariant (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ) : Prop :=
  ∀ a y : T, (θ (a + y)).comp
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun z : T => a + z) y) = θ y

/-- Local primitives live on actual open subsets; no extension to all of M is assumed. -/
def LocalPrimitiveOutput (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ x : M, ∃ O : TopologicalSpace.Opens M, x ∈ O ∧
    ∃ h : O → ℂ, ∃ hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h,
      DifferentialForm.pullback (fun y : O => (y : M)) (contMDiff_subtype_val)
        α = dFunction (realPrimitive h hh) ∧
      DifferentialForm.exteriorDerivative
        (ComplexManifold.canonicalDC (realPrimitive h hh)) = 0 ∧
      (∀ y : O, asCovector (ComplexManifold.canonicalDC (realPrimitive h hh)) y =
        ComplexManifold.canonicalDCCovector (realPrimitive h hh) y)

/-- Every original Kähler metric is quantified after the form, with no volume premise. -/
def HarmonicOutput (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  DifferentialForm.exteriorDerivative α = 0 ∧
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M,
    ComplexDifferential.CanonicalKahler.Hermitian g →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    (∀ x, deltaOne g α x = 0) ∧ (∀ x, hodgeHeat g α x = 0) ∧
    (∀ x, connLaplacianOneForm g (asCovector α) x = ricciAction g α x)

/-- Actual tensor comparison f* h_flat ≤ C g. This is a geometric comparison,
not a premise asserting bounded map energy or a bound on the desired form. -/
def MetricComparison (U : TorusUniformization (F := F) (T := T)) (D : DescentData U)
    (f : M → T) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ) : Prop :=
  ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
    U.flatNormSq D (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) ≤ C * g.inner x v v

/-- A dimension-explicit bound suffices; no optimal constant is claimed. -/
def physicalBoundConstant (ℓ : F →L[ℂ] ℂ) (C : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) * ‖ℓ‖ ^ 2 * C

/-- The same physical one-form satisfies the explicit tensor-comparison bound. -/
def BoundOutput (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (ℓ : F →L[ℂ] ℂ)
    (f : M → T) (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ), 0 ≤ C →
    MetricComparison U D f g C → ∀ x, normSq g α x ≤ physicalBoundConstant (E := E) ℓ C

/-- Physical L² is the square integrability of the ORIGINAL metric dual length.
There is no assertion about a minimal closed form domain or a Friedrichs realization. -/
def FiniteVolumeOutput [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (_ℓ : F →L[ℂ] ℂ)
    (f : M → T) (α : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ), 0 ≤ C →
    MetricComparison U D f g C →
    riemannianVolumeMeasure 𝓘(ℝ, E) M g univ < (⊤ : ENNReal) →
    MemLp (fun x => PengPhysicalPoincarePrimitive.covectorLength g x (asCovector α x))
      2 (riemannianVolumeMeasure 𝓘(ℝ, E) M g)

/-- Complete native target geometry, including independence of the chosen lift.
The flat metric and the holomorphic form are OUTPUTS, not assumed estimates. -/
def TargetContract (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  (∀ a : T, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (fun y : T => a + y)) ∧
  (∀ ℓ : F →L[ℂ] ℂ, UniformizedOneForm U ℓ (U.theta ℓ) ∧
    HolomorphicCovector (U.theta ℓ) ∧ TranslationInvariant (U.theta ℓ) ∧
    (∀ y v, torusRealForm U D ℓ y ![v] = (U.theta ℓ y v).re)) ∧
  (∀ z : F, ∀ v : F,
    U.flatNormSq D (U.projection z)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z v) = ‖v‖ ^ 2) ∧
  (∃ h : SmoothRiemannianMetric 𝓘(ℝ, F) T,
    ComplexDifferential.CanonicalKahler.Hermitian h ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm h) = 0 ∧
    (∀ y v, h.inner y v v = U.flatNormSq D y v))

/-- Full native family for the constructed physical gamma. -/
def NativeContract [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  TargetContract U D ∧ ∀ (ℓ : F →L[ℂ] ℂ) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f),
    LocalPrimitiveOutput (gamma U D ℓ f hf) ∧ HarmonicOutput (gamma U D ℓ f hf) ∧
    BoundOutput U D ℓ f (gamma U D ℓ f hf) ∧ FiniteVolumeOutput U D ℓ f (gamma U D ℓ f hf)

/-- Original family: the supplied holomorphic covector has its literal constant
covering coefficient. The whole real form, local primitives and metric results
are produced without replacing the manifold, map, theta, J or volume. -/
def OriginalContract [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  ∀ (ℓ : F →L[ℂ] ℂ)
    (θ : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ), UniformizedOneForm U ℓ θ →
    ∀ (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f),
    ∃ α : DifferentialForm 𝓘(ℝ, E) M 1,
      (∀ x v, α x ![v] = (θ (f x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x v)).re) ∧
      α = gamma U D ℓ f hf ∧ LocalPrimitiveOutput α ∧ HarmonicOutput α ∧
      BoundOutput U D ℓ f α ∧ FiniteVolumeOutput U D ℓ f α

/-- Consumer is conditional on an ALREADY supplied global cohomological
decomposition and the separate scalar geometric premises. It cannot create it. -/
def DecompositionConsumer [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) : Prop :=
  NativeContract (E := E) (M := M) U D →
  ∀ (ℓ : F →L[ℂ] ℂ) (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ),
    0 ≤ C → MetricComparison U D f g C →
    PengPhysicalPoincarePrimitive.NativeContract g →
    PengPhysicalPoincarePrimitive.GeometricPremises g →
    ∀ (u : M → ℝ) (G : ∀ x : M, TangentSpace 𝓘(ℝ, E) x),
      PengPhysicalPoincarePrimitive.LocalWeakPair g u G →
      PengPhysicalPoincarePrimitive.FiniteGradientEnergy g G →
      let α := fun x => asCovector (gamma U D ℓ f hf) x + g.inner x (G x)
      MemLp (fun x => PengPhysicalPoincarePrimitive.covectorLength g x (α x)) 2
        (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      ∃ (v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (αn : ℕ → DifferentialForm 𝓘(ℝ, E) M 1),
        (∀ n, HasCompactSupport (v n : M → ℝ)) ∧
        (∀ n, αn n = gamma U D ℓ f hf + dFunction (v n)) ∧
        (∀ n, DifferentialForm.exteriorDerivative (αn n) = 0) ∧
        Tendsto (fun n => eLpNorm
          (fun x => PengPhysicalPoincarePrimitive.covectorLength g x
            (asCovector (αn n) x - α x)) 2 (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
          atTop (𝓝 0)

end HolomorphicPullbackHarmonic.OriginalStatements

end HarmonicOriginalInput

-- BEGIN HarmonicEntire
-- Input SHA256 7a697d03317b0739e769e9a59deca3a2b24add4bd555ca89312d11e5efeccfef
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Whole statement producer, without target proof execution. -/

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicEntireInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- General naturality obligation on every open submanifold. This is a named
dependency to PROVE, not an extra hypothesis of OriginalContract/NativeContract. -/
def OpenRestrictionContract : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (O : TopologicalSpace.Opens M),
    (ComplexDifferential.CanonicalKahler.Hermitian g →
      ComplexDifferential.CanonicalKahler.Hermitian (g.restrictOpen O)) ∧
    (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
      DifferentialForm.exteriorDerivative
        (ComplexManifold.canonicalFundamentalForm (g.restrictOpen O)) = 0) ∧
    (∀ (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : O),
      deltaOne (g.restrictOpen O)
        (DifferentialForm.pullback (fun y : O => (y : M)) contMDiff_subtype_val α) x =
      deltaOne g α x)

/-- Complete unconditional producer. The descent proof packet, target geometry,
open-restriction naturality and the original/native consumers are all outputs.
No TargetContract, OpenRestrictionContract or DescentData is a final premise. -/
def CompleteNativeFamily [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) : Prop :=
  ∃ D : DescentData U,
    TargetContract U D ∧ OpenRestrictionContract (E := E) (M := M) ∧
    NativeContract (E := E) (M := M) U D ∧ OriginalContract (E := E) (M := M) U D ∧
    DecompositionConsumer (E := E) (M := M) U D

end HolomorphicPullbackHarmonic

end HarmonicEntireInput

-- BEGIN HarmonicOriginalEntire
-- Input SHA256 50d6c2e4f90747e20a101b638082726d3682b1bdbbe379ddc1bdce7f33d755bc
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Whole statement producer, without target proof execution. -/

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicOriginalEntireInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.OriginalStatements
open HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- General naturality obligation on every open submanifold. This is a named
dependency to PROVE, not an extra hypothesis of OriginalContract/NativeContract. -/
def OpenRestrictionContract : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (O : TopologicalSpace.Opens M),
    (ComplexDifferential.CanonicalKahler.Hermitian g →
      ComplexDifferential.CanonicalKahler.Hermitian (g.restrictOpen O)) ∧
    (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
      DifferentialForm.exteriorDerivative
        (ComplexManifold.canonicalFundamentalForm (g.restrictOpen O)) = 0) ∧
    (∀ (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : O),
      deltaOne (g.restrictOpen O)
        (DifferentialForm.pullback (fun y : O => (y : M)) contMDiff_subtype_val α) x =
      deltaOne g α x)

/-- Complete unconditional producer. The descent proof packet, target geometry,
open-restriction naturality and the original/native consumers are all outputs.
No TargetContract, OpenRestrictionContract or DescentData is a final premise. -/
def CompleteNativeFamily [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) : Prop :=
  ∃ D : DescentData U,
    TargetContract U D ∧ OpenRestrictionContract (E := E) (M := M) ∧
    NativeContract (E := E) (M := M) U D ∧ OriginalContract (E := E) (M := M) U D ∧
    DecompositionConsumer (E := E) (M := M) U D

end HolomorphicPullbackHarmonic.OriginalStatements

end HarmonicOriginalEntireInput

-- BEGIN HarmonicModels
-- Input SHA256 67bc6b5da9a39edbc19277fe930efcf0f78a1f199df0e9c829eded6f4bfbc4b8
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Complete genuine model statement coverage. Model carriers, topologies and
coverings are the independently accepted Fable a22612e7 source. All properties
below are propositions to be proved; no model target proof is executed.
-/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicModelsInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.Models
open FCapacityNineConsumers

private local instance : AddCommGroup SquareTorus :=
  inferInstanceAs (AddCommGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : IsTopologicalAddGroup SquareTorus :=
  inferInstanceAs (IsTopologicalAddGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : CompactSpace SquareTorus := square_torus_topology.1
private local instance : T2Space SquareTorus := square_torus_topology.2.1
private local instance : ChartedSpace ℂ SquareTorus := squareTorusCharts
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := squareTorus_isManifold
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold

/-- Reuse the existing quotient projection and actual canonical complex atlas. -/
def squareUniformization : TorusUniformization (F := ℂ) (T := SquareTorus) where
  projection :=
    { toFun := SquareTorus.proj
      map_zero' := by
        change ((↑((0 : ℂ).re), ↑((0 : ℂ).im)) :
          AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) = (0, 0)
        simp
      map_add' := by
        intro z w
        change ((↑(z + w).re, ↑(z + w).im) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) =
          ((z.re : AddCircle (1 : ℝ)) + (w.re : AddCircle (1 : ℝ)),
            (z.im : AddCircle (1 : ℝ)) + (w.im : AddCircle (1 : ℝ)))
        simp }
  surjective := square_torus_proj.2
  localBiholomorph :=
    isLocalDiffeomorph_chartedSpaceOfRightInverse square_torus_proj.1
      square_torus_proj.2.hasRightInverse.choose_spec
      (fun z w h => SquareTorus.proj_deck (𝕜 := ℂ) z w h)


/-- The exact descended real identity coefficient. -/
def squareOneForm (D : DescentData squareUniformization) :
    DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 1 :=
  torusRealForm squareUniformization D (ContinuousLinearMap.id ℂ ℂ)

/-- Actual periodic loop in the original quotient torus. -/
def squareLoop (t : ℝ) : SquareTorus := SquareTorus.proj (t : ℂ)

/-- Original nonzero form and actual period, without a contract hypothesis. -/
def IdentityTorusContract (D : DescentData squareUniformization) : Prop :=
  gamma squareUniformization D (ContinuousLinearMap.id ℂ ℂ) id contMDiff_id = squareOneForm D ∧
  DifferentialForm.exteriorDerivative (squareOneForm D) = 0 ∧
  (∀ z v : ℂ, squareOneForm D (SquareTorus.proj z) ![v] = v.re) ∧
  squareOneForm D (SquareTorus.proj 0) ![(1 : ℂ)] = 1 ∧
  squareLoop 0 = squareLoop 1 ∧
  (∫ t in (0 : ℝ)..1, squareOneForm D (squareLoop t)
    ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) squareLoop t (1 : ℝ)]) = 1

private local instance : MeasurableSpace SquareTorus := borel SquareTorus
private local instance : BorelSpace SquareTorus := ⟨rfl⟩

/-- The actual descended metric and C=1 comparison are produced together with
finite physical volume, harmonicity, and L2 for the very same nonzero form. -/
def SquareMetricContract (D : DescentData squareUniformization) : Prop :=
  ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) SquareTorus,
    ComplexDifferential.CanonicalKahler.Hermitian g ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
    (∀ y v, g.inner y v v = squareUniformization.flatNormSq D y v) ∧
    (∀ z v w : ℂ, g.inner (SquareTorus.proj z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z w) = inner ℝ v w) ∧
    MetricComparison squareUniformization D id g 1 ∧
    riemannianVolumeMeasure 𝓘(ℝ, ℂ) SquareTorus g univ < (⊤ : ENNReal) ∧
    LocalPrimitiveOutput (squareOneForm D) ∧ HarmonicOutput (squareOneForm D) ∧
    (∀ x, deltaOne g (squareOneForm D) x = 0) ∧
    (∀ x, hodgeHeat g (squareOneForm D) x = 0) ∧
    (∀ x, connLaplacianOneForm g (asCovector (squareOneForm D)) x =
      ricciAction g (squareOneForm D) x) ∧
    (∀ x, normSq g (squareOneForm D) x ≤
      physicalBoundConstant (E := ℂ) (ContinuousLinearMap.id ℂ ℂ) 1) ∧
    MemLp (fun x => PengPhysicalPoincarePrimitive.covectorLength g x
      (asCovector (squareOneForm D) x)) 2 (riemannianVolumeMeasure 𝓘(ℝ, ℂ) SquareTorus g)

/-- Actual nonlinear map into the original square torus. -/
def quadraticMap (z : ℂ) : SquareTorus := SquareTorus.proj (z ^ 2)

/-- Literal pullback; its map's smoothness uses only existing library results. -/
def quadraticForm (D : DescentData squareUniformization) :
    DifferentialForm 𝓘(ℝ, ℂ) ℂ 1 :=
  gamma squareUniformization D (ContinuousLinearMap.id ℂ ℂ) quadraticMap
    (squareUniformization.localBiholomorph.contMDiff.comp (contDiff_id.pow 2).contMDiff)

/-- Genuine variation of the pulled-back coefficient and of the map itself. -/
def NonconstantPullbackContract (D : DescentData squareUniformization) : Prop :=
  ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ quadraticMap ∧
  (∀ z v : ℂ, quadraticForm D z ![v] = (2 * z * v).re) ∧
  quadraticForm D 0 ![(1 : ℂ)] = 0 ∧ quadraticForm D 1 ![(1 : ℂ)] = 2 ∧
  ¬ ∃ y : SquareTorus, quadraticMap = fun _ => y

/-- Concrete Euclidean harmonic and rough-Ricci outputs for the quadratic map.
No global boundedness or finite Euclidean volume premise is imposed. -/
def QuadraticHarmonicContract (D : DescentData squareUniformization) : Prop :=
  let g := euclideanMetric (E := ℂ)
  ComplexDifferential.CanonicalKahler.Hermitian g ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
  LocalPrimitiveOutput (quadraticForm D) ∧ HarmonicOutput (quadraticForm D) ∧
  DifferentialForm.exteriorDerivative (quadraticForm D) = 0 ∧
  (∀ x, deltaOne g (quadraticForm D) x = 0) ∧
  (∀ x, hodgeHeat g (quadraticForm D) x = 0) ∧
  (∀ x, connLaplacianOneForm g (asCovector (quadraticForm D)) x =
    ricciAction g (quadraticForm D) x)

/-- The inhabited zero-dimensional complex vector space. -/
abbrev PointModel := EuclideanSpace ℂ (Fin 0)
private local instance : InnerProductSpace ℝ PointModel :=
  InnerProductSpace.rclikeToReal ℂ PointModel

/-- Actual identity covering in complex rank zero. -/
def pointUniformization : TorusUniformization (F := PointModel) (T := PointModel) where
  projection := AddMonoidHom.id PointModel
  surjective := Function.surjective_id
  localBiholomorph := (Diffeomorph.refl 𝓘(ℂ, PointModel) PointModel ∞).isLocalDiffeomorph

/-- The rank-zero form and the original Euclidean metric. -/
def PointContract (D : DescentData pointUniformization) : Prop :=
  Nonempty PointModel ∧ Module.finrank ℂ PointModel = 0 ∧
  torusRealForm pointUniformization D (0 : PointModel →L[ℂ] ℂ) = 0 ∧
  ComplexDifferential.CanonicalKahler.Hermitian (euclideanMetric (E := PointModel)) ∧
  DifferentialForm.exteriorDerivative
    (ComplexManifold.canonicalFundamentalForm (euclideanMetric (E := PointModel))) = 0

section EmptyModel
private local instance : TopologicalSpace Empty := ⊥
private local instance : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold

/-- Original metric on the empty manifold. -/
def emptyMetric : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty where
  inner := fun x => nomatch x
  symm := fun x => nomatch x
  pos := fun x => nomatch x
  isVonNBounded := fun x => nomatch x
  contMDiff := fun x => nomatch x

/-- Actual map on the empty carrier. -/
def emptyMap : Empty → SquareTorus := fun x => nomatch x

/-- Empty-carrier coverage remains separate from the inhabited model. -/
def EmptyContract (D : DescentData squareUniformization) : Prop :=
  ComplexDifferential.CanonicalKahler.Hermitian emptyMetric ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm emptyMetric) = 0 ∧
  gamma (E := ℂ) squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
      emptyMap (fun x => nomatch x) = 0 ∧
  (∀ x : Empty, deltaOne emptyMetric
    (gamma (E := ℂ) squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
      emptyMap (fun x => nomatch x)) x = 0)
end EmptyModel

/-- All actual model constructions and outputs are produced, with no model premises. -/
def GenuineModelsContract : Prop :=
  (∃ D : DescentData squareUniformization,
    IdentityTorusContract D ∧ SquareMetricContract D ∧
    NonconstantPullbackContract D ∧ QuadraticHarmonicContract D ∧ EmptyContract D) ∧
  (∃ D : DescentData pointUniformization, PointContract D)

end HolomorphicPullbackHarmonic.Models

end HarmonicModelsInput

-- BEGIN HarmonicOriginalModels
-- Input SHA256 ea4af19521948e2107203f796dd0dfbfd2c41e2dec59611e883d39496057ad0d
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Complete genuine model statement coverage. Model carriers, topologies and
coverings are the independently accepted Fable a22612e7 source. All properties
below are propositions to be proved; no model target proof is executed.
-/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicOriginalModelsInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.OriginalModels
open HolomorphicPullbackHarmonic.OriginalStatements
open FCapacityNineConsumers

private local instance : AddCommGroup SquareTorus :=
  inferInstanceAs (AddCommGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : IsTopologicalAddGroup SquareTorus :=
  inferInstanceAs (IsTopologicalAddGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : CompactSpace SquareTorus := square_torus_topology.1
private local instance : T2Space SquareTorus := square_torus_topology.2.1
private local instance : ChartedSpace ℂ SquareTorus := squareTorusCharts
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := squareTorus_isManifold
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold

/-- Reuse the existing quotient projection and actual canonical complex atlas. -/
def squareUniformization : TorusUniformization (F := ℂ) (T := SquareTorus) where
  projection :=
    { toFun := SquareTorus.proj
      map_zero' := by
        change ((↑((0 : ℂ).re), ↑((0 : ℂ).im)) :
          AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) = (0, 0)
        simp
      map_add' := by
        intro z w
        change ((↑(z + w).re, ↑(z + w).im) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) =
          ((z.re : AddCircle (1 : ℝ)) + (w.re : AddCircle (1 : ℝ)),
            (z.im : AddCircle (1 : ℝ)) + (w.im : AddCircle (1 : ℝ)))
        simp }
  surjective := square_torus_proj.2
  localBiholomorph :=
    isLocalDiffeomorph_chartedSpaceOfRightInverse square_torus_proj.1
      square_torus_proj.2.hasRightInverse.choose_spec
      (fun z w h => SquareTorus.proj_deck (𝕜 := ℂ) z w h)


/-- The exact descended real identity coefficient. -/
def squareOneForm (D : DescentData squareUniformization) :
    DifferentialForm 𝓘(ℝ, ℂ) SquareTorus 1 :=
  torusRealForm squareUniformization D (ContinuousLinearMap.id ℂ ℂ)

/-- Actual periodic loop in the original quotient torus. -/
def squareLoop (t : ℝ) : SquareTorus := SquareTorus.proj (t : ℂ)

/-- Original nonzero form and actual period, without a contract hypothesis. -/
def IdentityTorusContract (D : DescentData squareUniformization) : Prop :=
  gamma squareUniformization D (ContinuousLinearMap.id ℂ ℂ) id contMDiff_id = squareOneForm D ∧
  DifferentialForm.exteriorDerivative (squareOneForm D) = 0 ∧
  (∀ z v : ℂ, squareOneForm D (SquareTorus.proj z) ![v] = v.re) ∧
  squareOneForm D (SquareTorus.proj 0) ![(1 : ℂ)] = 1 ∧
  squareLoop 0 = squareLoop 1 ∧
  (∫ t in (0 : ℝ)..1, squareOneForm D (squareLoop t)
    ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) squareLoop t (1 : ℝ)]) = 1

private local instance : MeasurableSpace SquareTorus := borel SquareTorus
private local instance : BorelSpace SquareTorus := ⟨rfl⟩

/-- The actual descended metric and C=1 comparison are produced together with
finite physical volume, harmonicity, and L2 for the very same nonzero form. -/
def SquareMetricContract (D : DescentData squareUniformization) : Prop :=
  ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) SquareTorus,
    ComplexDifferential.CanonicalKahler.Hermitian g ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
    (∀ y v, g.inner y v v = squareUniformization.flatNormSq D y v) ∧
    (∀ z v w : ℂ, g.inner (SquareTorus.proj z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj z w) = inner ℝ v w) ∧
    MetricComparison squareUniformization D id g 1 ∧
    riemannianVolumeMeasure 𝓘(ℝ, ℂ) SquareTorus g univ < (⊤ : ENNReal) ∧
    LocalPrimitiveOutput (squareOneForm D) ∧ HarmonicOutput (squareOneForm D) ∧
    (∀ x, deltaOne g (squareOneForm D) x = 0) ∧
    (∀ x, hodgeHeat g (squareOneForm D) x = 0) ∧
    (∀ x, connLaplacianOneForm g (asCovector (squareOneForm D)) x =
      ricciAction g (squareOneForm D) x) ∧
    (∀ x, normSq g (squareOneForm D) x ≤
      physicalBoundConstant (E := ℂ) (ContinuousLinearMap.id ℂ ℂ) 1) ∧
    MemLp (fun x => PengPhysicalPoincarePrimitive.covectorLength g x
      (asCovector (squareOneForm D) x)) 2 (riemannianVolumeMeasure 𝓘(ℝ, ℂ) SquareTorus g)

/-- Actual nonlinear map into the original square torus. -/
def quadraticMap (z : ℂ) : SquareTorus := SquareTorus.proj (z ^ 2)

/-- Literal pullback; its map's smoothness uses only existing library results. -/
def quadraticForm (D : DescentData squareUniformization) :
    DifferentialForm 𝓘(ℝ, ℂ) ℂ 1 :=
  gamma squareUniformization D (ContinuousLinearMap.id ℂ ℂ) quadraticMap
    (squareUniformization.localBiholomorph.contMDiff.comp (contDiff_id.pow 2).contMDiff)

/-- Genuine variation of the pulled-back coefficient and of the map itself. -/
def NonconstantPullbackContract (D : DescentData squareUniformization) : Prop :=
  ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ quadraticMap ∧
  (∀ z v : ℂ, quadraticForm D z ![v] = (2 * z * v).re) ∧
  quadraticForm D 0 ![(1 : ℂ)] = 0 ∧ quadraticForm D 1 ![(1 : ℂ)] = 2 ∧
  ¬ ∃ y : SquareTorus, quadraticMap = fun _ => y

/-- Concrete Euclidean harmonic and rough-Ricci outputs for the quadratic map.
No global boundedness or finite Euclidean volume premise is imposed. -/
def QuadraticHarmonicContract (D : DescentData squareUniformization) : Prop :=
  let g := euclideanMetric (E := ℂ)
  ComplexDifferential.CanonicalKahler.Hermitian g ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
  LocalPrimitiveOutput (quadraticForm D) ∧ HarmonicOutput (quadraticForm D) ∧
  DifferentialForm.exteriorDerivative (quadraticForm D) = 0 ∧
  (∀ x, deltaOne g (quadraticForm D) x = 0) ∧
  (∀ x, hodgeHeat g (quadraticForm D) x = 0) ∧
  (∀ x, connLaplacianOneForm g (asCovector (quadraticForm D)) x =
    ricciAction g (quadraticForm D) x)

/-- The inhabited zero-dimensional complex vector space. -/
abbrev PointModel := EuclideanSpace ℂ (Fin 0)
private local instance : InnerProductSpace ℝ PointModel :=
  InnerProductSpace.rclikeToReal ℂ PointModel

/-- Actual identity covering in complex rank zero. -/
def pointUniformization : TorusUniformization (F := PointModel) (T := PointModel) where
  projection := AddMonoidHom.id PointModel
  surjective := Function.surjective_id
  localBiholomorph := (Diffeomorph.refl 𝓘(ℂ, PointModel) PointModel ∞).isLocalDiffeomorph

/-- The rank-zero form and the original Euclidean metric. -/
def PointContract (D : DescentData pointUniformization) : Prop :=
  Nonempty PointModel ∧ Module.finrank ℂ PointModel = 0 ∧
  torusRealForm pointUniformization D (0 : PointModel →L[ℂ] ℂ) = 0 ∧
  ComplexDifferential.CanonicalKahler.Hermitian (euclideanMetric (E := PointModel)) ∧
  DifferentialForm.exteriorDerivative
    (ComplexManifold.canonicalFundamentalForm (euclideanMetric (E := PointModel))) = 0

section EmptyModel
private local instance : TopologicalSpace Empty := ⊥
private local instance : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold

/-- Original metric on the empty manifold. -/
def emptyMetric : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty where
  inner := fun x => nomatch x
  symm := fun x => nomatch x
  pos := fun x => nomatch x
  isVonNBounded := fun x => nomatch x
  contMDiff := fun x => nomatch x

/-- Actual map on the empty carrier. -/
def emptyMap : Empty → SquareTorus := fun x => nomatch x

/-- Empty-carrier coverage remains separate from the inhabited model. -/
def EmptyContract (D : DescentData squareUniformization) : Prop :=
  ComplexDifferential.CanonicalKahler.Hermitian emptyMetric ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm emptyMetric) = 0 ∧
  gamma (E := ℂ) squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
      emptyMap (fun x => nomatch x) = 0 ∧
  (∀ x : Empty, deltaOne emptyMetric
    (gamma (E := ℂ) squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
      emptyMap (fun x => nomatch x)) x = 0)
end EmptyModel

/-- All actual model constructions and outputs are produced, with no model premises. -/
def GenuineModelsContract : Prop :=
  (∃ D : DescentData squareUniformization,
    IdentityTorusContract D ∧ SquareMetricContract D ∧
    NonconstantPullbackContract D ∧ QuadraticHarmonicContract D ∧ EmptyContract D) ∧
  (∃ D : DescentData pointUniformization, PointContract D)

end HolomorphicPullbackHarmonic.OriginalModels

end HarmonicOriginalModelsInput

-- BEGIN HarmonicWhole
-- Input SHA256 65b42052e190d3eb18d66fde8e01335b8e3801650d2c00a09238d601979d75a8
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Complete proposed statement and model gate; no target proof. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicWholeInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Every original/native producer and every genuine model is a conclusion. -/
def EntireStatementFamily [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) : Prop :=
  CompleteNativeFamily (E := E) (M := M) U ∧ Models.GenuineModelsContract

end HolomorphicPullbackHarmonic

end HarmonicWholeInput

-- BEGIN HarmonicOriginalWhole
-- Input SHA256 cdf8bd23aa2328d9cd4f89b1d3c79dab829ba02a9688bba8c268758ae45ad02b
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Complete proposed statement and model gate; no target proof. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicOriginalWholeInput
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.OriginalStatements
open HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Every original/native producer and every genuine model is a conclusion. -/
def EntireStatementFamily [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) : Prop :=
  CompleteNativeFamily (E := E) (M := M) U ∧ OriginalModels.GenuineModelsContract

end HolomorphicPullbackHarmonic.OriginalStatements

end HarmonicOriginalWholeInput

-- BEGIN HarmonicIdentities
-- Input SHA256 61fb2e32975cbfcfaea645f405f84cd98a9d3ad0d111b550e13143c070af2dff
section HarmonicIdentitiesInput
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Exact original/native type, constant and full-body equalities for the entire family. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let pairs := #[
    (`HolomorphicPullbackHarmonic.OriginalStatements.gamma,
      `HolomorphicPullbackHarmonic.gamma, `gamma),
    (`HolomorphicPullbackHarmonic.OriginalStatements.UniformizedOneForm,
      `HolomorphicPullbackHarmonic.UniformizedOneForm, `UniformizedOneForm),
    (`HolomorphicPullbackHarmonic.OriginalStatements.HolomorphicCovector,
      `HolomorphicPullbackHarmonic.HolomorphicCovector, `HolomorphicCovector),
    (`HolomorphicPullbackHarmonic.OriginalStatements.TranslationInvariant,
      `HolomorphicPullbackHarmonic.TranslationInvariant, `TranslationInvariant),
    (`HolomorphicPullbackHarmonic.OriginalStatements.LocalPrimitiveOutput,
      `HolomorphicPullbackHarmonic.LocalPrimitiveOutput, `LocalPrimitiveOutput),
    (`HolomorphicPullbackHarmonic.OriginalStatements.HarmonicOutput,
      `HolomorphicPullbackHarmonic.HarmonicOutput, `HarmonicOutput),
    (`HolomorphicPullbackHarmonic.OriginalStatements.MetricComparison,
      `HolomorphicPullbackHarmonic.MetricComparison, `MetricComparison),
    (`HolomorphicPullbackHarmonic.OriginalStatements.physicalBoundConstant,
      `HolomorphicPullbackHarmonic.physicalBoundConstant, `physicalBoundConstant),
    (`HolomorphicPullbackHarmonic.OriginalStatements.BoundOutput,
      `HolomorphicPullbackHarmonic.BoundOutput, `BoundOutput),
    (`HolomorphicPullbackHarmonic.OriginalStatements.FiniteVolumeOutput,
      `HolomorphicPullbackHarmonic.FiniteVolumeOutput, `FiniteVolumeOutput),
    (`HolomorphicPullbackHarmonic.OriginalStatements.TargetContract,
      `HolomorphicPullbackHarmonic.TargetContract, `TargetContract),
    (`HolomorphicPullbackHarmonic.OriginalStatements.NativeContract,
      `HolomorphicPullbackHarmonic.NativeContract, `NativeContract),
    (`HolomorphicPullbackHarmonic.OriginalStatements.OriginalContract,
      `HolomorphicPullbackHarmonic.OriginalContract, `OriginalContract),
    (`HolomorphicPullbackHarmonic.OriginalStatements.DecompositionConsumer,
      `HolomorphicPullbackHarmonic.DecompositionConsumer, `DecompositionConsumer),
    (`HolomorphicPullbackHarmonic.OriginalStatements.OpenRestrictionContract,
      `HolomorphicPullbackHarmonic.OpenRestrictionContract, `OpenRestrictionContract),
    (`HolomorphicPullbackHarmonic.OriginalStatements.CompleteNativeFamily,
      `HolomorphicPullbackHarmonic.CompleteNativeFamily, `CompleteNativeFamily),
    (`HolomorphicPullbackHarmonic.OriginalStatements.EntireStatementFamily,
      `HolomorphicPullbackHarmonic.EntireStatementFamily, `EntireStatementFamily),
    (`HolomorphicPullbackHarmonic.OriginalModels.squareUniformization,
      `HolomorphicPullbackHarmonic.Models.squareUniformization, `modelSquareUniformization),
    (`HolomorphicPullbackHarmonic.OriginalModels.squareOneForm,
      `HolomorphicPullbackHarmonic.Models.squareOneForm, `modelSquareOneForm),
    (`HolomorphicPullbackHarmonic.OriginalModels.squareLoop,
      `HolomorphicPullbackHarmonic.Models.squareLoop, `modelSquareLoop),
    (`HolomorphicPullbackHarmonic.OriginalModels.IdentityTorusContract,
      `HolomorphicPullbackHarmonic.Models.IdentityTorusContract, `modelIdentityTorusContract),
    (`HolomorphicPullbackHarmonic.OriginalModels.SquareMetricContract,
      `HolomorphicPullbackHarmonic.Models.SquareMetricContract, `modelSquareMetricContract),
    (`HolomorphicPullbackHarmonic.OriginalModels.quadraticMap,
      `HolomorphicPullbackHarmonic.Models.quadraticMap, `modelQuadraticMap),
    (`HolomorphicPullbackHarmonic.OriginalModels.quadraticForm,
      `HolomorphicPullbackHarmonic.Models.quadraticForm, `modelQuadraticForm),
    (`HolomorphicPullbackHarmonic.OriginalModels.NonconstantPullbackContract,
      `HolomorphicPullbackHarmonic.Models.NonconstantPullbackContract,
      `modelNonconstantPullbackContract),
    (`HolomorphicPullbackHarmonic.OriginalModels.QuadraticHarmonicContract,
      `HolomorphicPullbackHarmonic.Models.QuadraticHarmonicContract,
      `modelQuadraticHarmonicContract),
    (`HolomorphicPullbackHarmonic.OriginalModels.PointModel,
      `HolomorphicPullbackHarmonic.Models.PointModel, `modelPointModel),
    (`HolomorphicPullbackHarmonic.OriginalModels.pointUniformization,
      `HolomorphicPullbackHarmonic.Models.pointUniformization, `modelPointUniformization),
    (`HolomorphicPullbackHarmonic.OriginalModels.PointContract,
      `HolomorphicPullbackHarmonic.Models.PointContract, `modelPointContract),
    (`HolomorphicPullbackHarmonic.OriginalModels.emptyMetric,
      `HolomorphicPullbackHarmonic.Models.emptyMetric, `modelEmptyMetric),
    (`HolomorphicPullbackHarmonic.OriginalModels.emptyMap,
      `HolomorphicPullbackHarmonic.Models.emptyMap, `modelEmptyMap),
    (`HolomorphicPullbackHarmonic.OriginalModels.EmptyContract,
      `HolomorphicPullbackHarmonic.Models.EmptyContract, `modelEmptyContract),
    (`HolomorphicPullbackHarmonic.OriginalModels.GenuineModelsContract,
      `HolomorphicPullbackHarmonic.Models.GenuineModelsContract, `modelGenuineModelsContract)]
  for (original, native, label) in pairs do
    let a ← getConstInfo original
    let b ← getConstInfo native
    unless a.levelParams.length == b.levelParams.length do
      throwError "Universe count mismatch: {original} versus {native}"
    for u in b.levelParams do
      unless a.levelParams.contains u do throwError "Unmatched native universe: {u}"
    let levels := b.levelParams.map Level.param
    let bType := b.type.instantiateLevelParams b.levelParams levels
    let some av := a.value? | throwError "Missing whole original body: {original}"
    let some bv := b.value? | throwError "Missing whole native body: {native}"
    let expressions := #[
      (`entireType, a.type, bType),
      (`entireConstant, mkConst original (a.levelParams.map Level.param), mkConst native levels),
      (`entireBody, av, bv.instantiateLevelParams b.levelParams levels)]
    for (kind, lhs, rhs) in expressions do
      let name := `HarmonicWholeIdentities ++ label ++ kind
      let (lhs, rhs) ← if kind == `entireConstant then pure (lhs, rhs) else do
        let mut copies : Array Expr := #[]
        for (side, expression) in #[(`original, lhs), (`native, rhs)] do
          let copyName := name ++ side
          addDecl <| .defnDecl {
            name := copyName
            levelParams := a.levelParams
            type := ← inferType expression
            value := expression
            hints := .abbrev
            safety := .safe }
          addDocStringCore copyName
            "Complete original or native expression copied directly from its compiled declaration."
          copies := copies.push (mkConst copyName (a.levelParams.map Level.param))
        pure (copies[0]!, copies[1]!)
      addDecl <| .thmDecl {
        name := name
        levelParams := a.levelParams
        type := ← mkEq lhs rhs
        value := ← mkEqRefl lhs }
      addDocStringCore name
        "Kernel equality of entire original and native expressions, \
        with all universes and instances."
      liftM <| IO.println s!"WHOLE_KERNEL_IDENTITY {name} {original} {native}"
    liftM <| IO.println s!"WHOLE_PAIR_UNIVERSES {label} original={a.levelParams} \
      native={b.levelParams}"
  liftM <| IO.println "ALL_33_PAIRS_99_IDENTITIES_FINISHED_REQUIRE_ZERO_EXIT"

end HarmonicIdentitiesInput

-- BEGIN HarmonicDescentProof
-- Input SHA256 372c574d2a23783ff65916f198699caa590e45322e6188941df020739a41e753
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Realification and deck-independent descent on the original covering. -/
noncomputable section HarmonicDescentProofInput
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uF uT
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

/-- Real scalar restriction on the original model space. -/
local instance descentRealNormedSpace : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
/-- The induced real manifold structure on the original atlas. -/
local instance descentRealManifold : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

namespace TorusUniformization
variable (U : TorusUniformization (F := F) (T := T))

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- Realification changes the scalar field, never the supplied charts. -/
theorem localDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ U.projection := by
  intro x
  obtain ⟨Φ, hx, heq⟩ := U.localBiholomorph x
  let Ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F T ∞ :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun :=
        ComplexDifferential.GlobalHermitianSectionCapacity.contMDiffOn_restrict_scalars
          Φ.contMDiffOn_toFun
      contMDiffOn_invFun :=
        ComplexDifferential.GlobalHermitianSectionCapacity.contMDiffOn_restrict_scalars
          Φ.contMDiffOn_invFun }
  exact ⟨Ψ, hx, heq⟩

end TorusUniformization

omit [FiniteDimensional ℂ F] in
/-- Evaluate the original linear real form on one vector. -/
theorem linearRealForm_apply (ℓ : F →L[ℂ] ℂ) (z v : F) :
    linearRealForm ℓ z ![v] = (ℓ v).re := by
  have h := congrArg (fun L => L v) (asCovector_dFunction (linearRealPrimitive ℓ) z)
  erw [asCovector_apply, mvfderiv_eq_fderiv] at h
  have hv : (fun _ : Fin 1 => v) = ![v] := by
    ext i
    fin_cases i
    rfl
  erw [hv] at h
  change linearRealForm ℓ z ![v] = fderiv ℝ (fun y : F => (ℓ y).re) z v at h
  exact h.trans (congrArg (fun L : F →L[ℝ] ℝ => L v)
    ((Complex.reCLM.comp (ℓ.restrictScalars ℝ)).hasFDerivAt (x := z)).fderiv)

/-- Translation in the original real model space. -/
def modelTranslation (c : F) : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

omit [FiniteDimensional ℂ F] in
/-- The derivative of model translation is the identity. -/
theorem mfderiv_modelTranslation (c z v : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (modelTranslation c) z v = v := by
  change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun u : F => u + c) z v = v
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The real linear form satisfies the genuine covering descent condition. -/
theorem linearRealForm_descends (U : TorusUniformization (F := F) (T := T))
    (ℓ : F →L[ℂ] ℂ) (x y : F) (h : U.projection x = U.projection y) :
    h ▸ (linearRealForm ℓ x).compContinuousLinearMap
        (U.localDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
      (linearRealForm ℓ y).compContinuousLinearMap
        (U.localDiffeomorph.mfderivToContinuousLinearEquiv
          (by simp) y).symm.toContinuousLinearMap := by
  obtain ⟨c, rfl⟩ : ∃ c, x = y + c := ⟨x - y, by abel⟩
  have hzero : U.projection c = 0 := by
    rw [map_add] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hcomp : U.projection ∘ (modelTranslation c : F → F) = U.projection := by
    funext z
    change U.projection (z + c) = U.projection z
    rw [map_add, hzero, add_zero]
  refine DifferentialForm.comp_inverse_mfderiv_eq_of_fiber_preserving
    (fun z => linearRealForm ℓ z) U.localDiffeomorph (modelTranslation c) hcomp ?_ y
  intro z v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have hd : (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (modelTranslation c) z (v i)) = v := by
    funext i
    exact mfderiv_modelTranslation c z (v i)
  rw [hd, hv]
  change linearRealForm ℓ (z + c) ![(v 0 : F)] = linearRealForm ℓ z ![(v 0 : F)]
  exact (linearRealForm_apply ℓ (z + c) (v 0)).trans
    (linearRealForm_apply ℓ z (v 0)).symm

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The produced proof packet for the literal DG descent construction. -/
theorem descentData (U : TorusUniformization (F := F) (T := T)) : DescentData U :=
  ⟨U.localDiffeomorph, linearRealForm_descends U⟩

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- Covering pullback of the descended form is the original linear differential. -/
theorem torusRealForm_pullback (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (ℓ : F →L[ℂ] ℂ) :
    DifferentialForm.pullback U.projection D.realLocalDiffeomorph.contMDiff (torusRealForm U D ℓ) =
      linearRealForm ℓ :=
  DifferentialForm.descend_pullback _ _ _ _

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- Closedness is proved by injective pullback along the actual covering. -/
theorem torusRealForm_closed (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (ℓ : F →L[ℂ] ℂ) :
    DifferentialForm.exteriorDerivative (torusRealForm U D ℓ) = 0 := by
  apply DifferentialForm.pullback_injective U.projection D.realLocalDiffeomorph.contMDiff
    U.surjective
    (fun z => (D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z).surjective)
  rw [DifferentialForm.exteriorDerivative_pullback, torusRealForm_pullback]
  change DifferentialForm.exteriorDerivative
    (DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunctionMap (linearRealPrimitive ℓ))) = _
  rw [DifferentialForm.exteriorDerivative_sq]
  ext x v
  simp [DifferentialForm.pullback_apply]

end HolomorphicPullbackHarmonic

end HarmonicDescentProofInput

-- BEGIN HarmonicPluriharmonicProof
-- Input SHA256 afc58e30cc3ff6da4630e7b35e89643af6b6afde0b18ccc9d0d6d799c71e50d7
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Pluriharmonic local primitives and their metric-general harmonic differential. -/

noncomputable section HarmonicPluriharmonicProofInput
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff

namespace HolomorphicPullbackHarmonic
universe uE uF uM uN

section OneManifold
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Whole native cotangent identification with the exact negative-half convention. -/
theorem asCovector_canonicalDC (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    asCovector (ComplexManifold.canonicalDC u) x =
      ComplexManifold.canonicalDCCovector u x := by
  ext v
  rw [asCovector_apply]
  have hv : (fun _ : Fin 1 => v) = ![v] := by
    ext i
    fin_cases i
    rfl
  rw [hv]
  change ComplexManifold.canonicalDC u x ![v] = _
  rw [ComplexManifold.canonicalDC_apply, ComplexManifold.canonicalDCCovector_apply]

omit [T2Space M] in
/-- The canonical construction is identical to the existing natural dC construction. -/
theorem canonicalDC_eq_manifoldDc (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ComplexManifold.canonicalDC u =
      ComplexDifferential.manifoldDc ComplexManifold.canonicalRealTangentJ u u.contMDiff := by
  apply ComplexDifferential.eq_manifoldDc_of_apply
  exact ComplexManifold.canonicalDC_apply u

/-- Pluriharmonicity of a genuine scalar primitive implies physical scalar harmonicity. -/
theorem laplacian_of_pluriharmonic
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hu : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC u) = 0)
    (x : M) : ΔG g u x = 0 := by
  rw [ComplexManifold.laplacian_canonicalDC g hg hc u x, hu,
    ComplexManifold.complexTrace_zero, mul_zero]

/-- A local pluriharmonic primitive produces closedness, codifferential zero and
the actual zero Hodge heat expression, for every original Kähler metric. -/
theorem differential_of_pluriharmonic
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hu : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC u) = 0) :
    DifferentialForm.exteriorDerivative (dFunction u) = 0 ∧
      (∀ x, deltaOne g (dFunction u) x = 0) ∧
      (∀ x, hodgeHeat g (dFunction u) x = 0) := by
  have hd : DifferentialForm.exteriorDerivative (dFunction u) = 0 :=
    DifferentialForm.exteriorDerivative_sq (DifferentialForm.ofFunctionMap u)
  have hdelta : deltaOne g (dFunction u) = fun _ => 0 := by
    funext x
    rw [deltaOne_dFunction, laplacian_of_pluriharmonic g hg hc u hu, neg_zero]
  refine ⟨hd, fun x => congrFun hdelta x, ?_⟩
  intro x
  rw [hodgeHeat, hdelta, hd, deltaTwo_zero, mvfderiv_const]
  simp

end OneManifold

section HolomorphicNaturality
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ N := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N] in
/-- Real smoothness is produced from the genuine original holomorphic map. -/
theorem real_smooth_of_holomorphic {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f :=
  contMDiffOn_univ.mp
    (ComplexDifferential.GlobalHermitianSectionCapacity.contMDiffOn_restrict_scalars
      hf.contMDiffOn)

omit [T2Space M] [T2Space N] in
/-- Canonical dC commutes with the actual holomorphic pullback. -/
theorem pullback_canonicalDC {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) :
    DifferentialForm.pullback f (real_smooth_of_holomorphic hf)
      (ComplexManifold.canonicalDC u) =
    ComplexManifold.canonicalDC
      (u.comp ⟨f, real_smooth_of_holomorphic hf⟩) := by
  rw [canonicalDC_eq_manifoldDc, canonicalDC_eq_manifoldDc]
  exact ComplexDifferential.pullback_manifoldDc
    ComplexManifold.canonicalRealTangentJ ComplexManifold.canonicalRealTangentJ
    (real_smooth_of_holomorphic hf)
    (fun x v => ComplexManifold.canonicalRealTangentJ_mfderiv
      (hf.mdifferentiable (by simp) x) v) u.contMDiff

omit [T2Space M] [T2Space N] in
/-- Pullback preserves pluriharmonicity without introducing a harmonicity premise. -/
theorem pullback_pluriharmonic {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (hu : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC u) = 0) :
    DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalDC (u.comp ⟨f, real_smooth_of_holomorphic hf⟩)) = 0 := by
  rw [← pullback_canonicalDC hf u, ← DifferentialForm.exteriorDerivative_pullback, hu]
  ext x v
  simp [DifferentialForm.pullback_apply]

end HolomorphicNaturality
/-- The genuine imaginary coordinate on the complex line. -/
def imagCoordinate : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ :=
  ⟨Complex.im, Complex.imCLM.contMDiff⟩

/-- Derivative of the real coordinate in the given model. -/
theorem realCoordinate_mvfderiv (z v : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) realCoordinate z v = v.re := by
  rw [mvfderiv_eq_fderiv]
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (Complex.reCLM.hasFDerivAt (x := z)).fderiv

/-- Derivative of the imaginary coordinate in the given model. -/
theorem imagCoordinate_mvfderiv (z v : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) imagCoordinate z v = v.im := by
  rw [mvfderiv_eq_fderiv]
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (Complex.imCLM.hasFDerivAt (x := z)).fderiv

/-- The real-part primitive has the literal positive-half imaginary differential. -/
theorem canonicalDC_realCoordinate :
    ComplexManifold.canonicalDC realCoordinate = (1 / 2 : ℝ) • dFunction imagCoordinate := by
  apply ContMDiffSection.ext
  intro z
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, ComplexManifold.canonicalDC_apply,
    ComplexDifferential.CanonicalKahler.canonicalJ_model, realCoordinate_mvfderiv]
  change -((Complex.I * (show ℂ from v 0)).re) / 2 =
    (1 / 2 : ℝ) * dFunction imagCoordinate z ![v 0]
  have hi := congrArg (fun L => L (v 0)) (asCovector_dFunction imagCoordinate z)
  erw [asCovector_apply, imagCoordinate_mvfderiv] at hi
  have hw : (fun _ : Fin 1 => v 0) = ![v 0] := by
    ext i
    fin_cases i
    rfl
  erw [hw] at hi
  change dFunction imagCoordinate z ![v 0] = (show ℂ from v 0).im at hi
  rw [hi]
  have hc (w : ℂ) : -((Complex.I * w).re) / 2 = (1 / 2 : ℝ) * w.im := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_neg]
    ring
  exact hc (v 0)

/-- Pluriharmonicity is computed from the coordinate and d squared, not assumed. -/
theorem realCoordinate_pluriharmonic :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC realCoordinate) = 0 := by
  rw [canonicalDC_realCoordinate, DifferentialForm.exteriorDerivative_smul]
  change (1 / 2 : ℝ) • DifferentialForm.exteriorDerivative
    (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap imagCoordinate)) = 0
  rw [DifferentialForm.exteriorDerivative_sq, smul_zero]

section OriginalComplexManifold
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
/-- The real primitive evaluates to the real part of the original function. -/
@[simp] theorem realPrimitive_apply (h : M → ℂ)
    (hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h) (x : M) :
    realPrimitive h hh x = (h x).re := rfl

omit [T2Space M] in
/-- Local holomorphic primitives produce pluriharmonicity under the original canonical J. -/
theorem realPrimitive_pluriharmonic (h : M → ℂ)
    (hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h) :
    DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalDC (realPrimitive h hh)) = 0 :=
  pullback_pluriharmonic hh realCoordinate realCoordinate_pluriharmonic

/-- On any actual local holomorphic coordinate neighborhood, the real differential
is harmonic for every original Kähler metric; no finite volume is used here. -/
theorem realPrimitive_harmonic (h : M → ℂ)
    (hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0) :
    DifferentialForm.exteriorDerivative (dFunction (realPrimitive h hh)) = 0 ∧
      (∀ x, deltaOne g (dFunction (realPrimitive h hh)) x = 0) ∧
      (∀ x, hodgeHeat g (dFunction (realPrimitive h hh)) x = 0) :=
  differential_of_pluriharmonic g hg hc (realPrimitive h hh)
    (realPrimitive_pluriharmonic h hh)

end OriginalComplexManifold
end HolomorphicPullbackHarmonic

end HarmonicPluriharmonicProofInput

-- BEGIN HarmonicRestrictionProof
-- Input SHA256 64b9e77d79ab7855837ef84fc0a50d4ea784db6082915c85f511f15e0b73bfe3
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Naturality on actual open submanifolds, for the original metric and forms. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicRestrictionProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The actual open inclusion preserves the constructed complex structure. -/
theorem canonicalJ_restrictOpen (O : TopologicalSpace.Opens M) (x : O)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    ComplexManifold.canonicalRealTangentJ (M := O) x v =
      ComplexManifold.canonicalRealTangentJ (M := M) (x : M) v := by
  have h := ComplexManifold.canonicalRealTangentJ_mfderiv
    ((contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞)).mdifferentiableAt
      (by simp) (x := x)) v
  simp only [mfderiv_subtype_val_apply] at h
  exact h

/-- Restriction preserves Hermitian compatibility with the original complex structure. -/
theorem hermitian_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (O : TopologicalSpace.Opens M) :
    ComplexDifferential.CanonicalKahler.Hermitian (g.restrictOpen O) := by
  intro x v w
  change g.inner (x : M) (ComplexManifold.canonicalRealTangentJ (M := O) x v)
      (ComplexManifold.canonicalRealTangentJ (M := O) x w) = g.inner (x : M) v w
  rw [canonicalJ_restrictOpen, canonicalJ_restrictOpen]
  exact hg (x : M) v w

/-- The literal fundamental form restricts even for a metric not assumed Hermitian. -/
theorem fundamentalForm_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (O : TopologicalSpace.Opens M) :
    DifferentialForm.pullback (fun y : O => (y : M)) contMDiff_subtype_val
      (ComplexManifold.canonicalFundamentalForm g) =
      ComplexManifold.canonicalFundamentalForm (g.restrictOpen O) := by
  apply ContMDiffSection.ext
  intro x
  ext v
  simp only [DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    mfderiv_subtype_val_apply]
  have hj : (ComplexManifold.canonicalRealTangentJ (M := O) x : E →L[ℝ] E) =
      ComplexManifold.canonicalRealTangentJ (M := M) (x : M) := by
    ext w
    exact canonicalJ_restrictOpen O x w
  let alt : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E [⋀^Fin 1]→L[ℝ] ℝ)
        (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
          (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap)
  change alt ((g.inner (x : M)).comp
      (ComplexManifold.canonicalRealTangentJ (M := M) (x : M))) v =
    alt ((g.inner (x : M)).comp (ComplexManifold.canonicalRealTangentJ (M := O) x)) v
  rw [hj]

/-- Raising the pulled-back covector is restriction of the original raised field. -/
theorem raiseForm_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (O : TopologicalSpace.Opens M) (α : DifferentialForm 𝓘(ℝ, E) M 1) :
    raiseForm (g.restrictOpen O)
      (DifferentialForm.pullback (fun y : O => (y : M)) contMDiff_subtype_val α) =
      restrictOpenTangentSection O (raiseForm g α) := by
  apply ContMDiffSection.ext
  intro x
  apply SmoothRiemannianMetric.eq_of_inner_eq_gen (g.restrictOpen O)
  intro v
  rw [restrictOpenTangentSection_apply]
  change (g.restrictOpen O).inner x
      (metricSharp (g.restrictOpen O) x
        (asCovector (DifferentialForm.pullback (fun y : O => (y : M))
          contMDiff_subtype_val α) x).toLinearMap) v =
    g.inner (x : M) (metricSharp g (x : M) (asCovector α (x : M)).toLinearMap) v
  erw [inner_metricSharp, inner_metricSharp]
  change α (x : M)
      (fun _ : Fin 1 => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : O => (y : M)) x v) =
    α (x : M) (fun _ : Fin 1 => v)
  congr 1
  funext i
  exact mfderiv_subtype_val_apply O x v

/-- The codifferential commutes with the actual open inclusion. -/
theorem deltaOne_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (O : TopologicalSpace.Opens M) (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : O) :
    deltaOne (g.restrictOpen O)
      (DifferentialForm.pullback (fun y : O => (y : M)) contMDiff_subtype_val α) x =
      deltaOne g α (x : M) := by
  rw [deltaOne_eq_neg_divergence, deltaOne_eq_neg_divergence, raiseForm_restrictOpen]
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint _ _
      BoundarylessManifold.isInteriorPoint,
    divergence_g_eq_leviCivita_divergence_of_isInteriorPoint _ _
      BoundarylessManifold.isInteriorPoint]
  exact congrArg Neg.neg (divergence_metricCov_restrictOpen g O (raiseForm g α) x)

/-- All three open-restriction obligations are conclusions. -/
theorem openRestrictionContract : OpenRestrictionContract (E := E) (M := M) := by
  intro g O
  refine ⟨fun hg => hermitian_restrictOpen g hg O, ?_, deltaOne_restrictOpen g O⟩
  intro hc
  rw [← fundamentalForm_restrictOpen, ← DifferentialForm.exteriorDerivative_pullback, hc]
  ext x v
  simp [DifferentialForm.pullback_apply]

end HolomorphicPullbackHarmonic

end HarmonicRestrictionProofInput

-- BEGIN HarmonicLocalLiftProof
-- Input SHA256 a51cec62fd7e36582c7112e3a3f146deb0cdc633becdde553689490c78758ca0
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Holomorphic primitives on actual open neighborhoods from local covering inverses. -/
noncomputable section HarmonicLocalLiftProofInput
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The chosen point is an actual preimage under the original surjection. -/
theorem TorusUniformization.projection_liftPoint
    (U : TorusUniformization (F := F) (T := T)) (y : T) :
    U.projection (U.liftPoint y) = y := (U.surjective y).choose_spec

/-- The open inverse-image neighborhood for the original local inverse. -/
def liftDomain (U : TorusUniformization (F := F) (T := T)) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) : TopologicalSpace.Opens M :=
  ⟨f ⁻¹' (U.inverseChart (U.liftPoint (f x))).source,
    (U.inverseChart (U.liftPoint (f x))).open_source.preimage hf.continuous⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The neighborhood contains its original base point. -/
theorem mem_liftDomain (U : TorusUniformization (F := F) (T := T)) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) : x ∈ liftDomain U f hf x := by
  change f x ∈ (U.localBiholomorph (U.liftPoint (f x))).localInverse.source
  simpa only [TorusUniformization.projection_liftPoint] using
    (U.localBiholomorph (U.liftPoint (f x))).localInverse_mem_source

/-- The actual covering lift on that neighborhood. -/
def localLift (U : TorusUniformization (F := F) (T := T)) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) : liftDomain U f hf x → F :=
  fun y => U.inverseChart (U.liftPoint (f x)) (f y)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The local covering lift is holomorphic. -/
theorem localLift_holomorphic (U : TorusUniformization (F := F) (T := T)) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (localLift U f hf x) := by
  intro y
  have hi := (U.inverseChart (U.liftPoint (f x))).contMDiffOn_toFun.contMDiffAt
    ((U.inverseChart (U.liftPoint (f x))).open_source.mem_nhds y.property)
  exact hi.comp y ((hf.comp contMDiff_subtype_val).contMDiffAt)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The local lift projects to the original map. -/
theorem localLift_projection (U : TorusUniformization (F := F) (T := T)) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) :
    U.projection ∘ localLift U f hf x = fun y : liftDomain U f hf x => f (y : M) := by
  funext y
  exact (U.localBiholomorph (U.liftPoint (f x))).localInverse_right_inv y.property

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] in
/-- Natural pullback of an exact real scalar differential, on the same carriers. -/
theorem pullback_dFunction (f : M → F) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (u : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) :
    DifferentialForm.pullback f hf (dFunction u) = dFunction (u.comp ⟨f, hf⟩) := by
  unfold dFunction
  erw [DifferentialForm.exteriorDerivative_pullback]
  congr 1

omit [FiniteDimensional ℂ F] [T2Space M] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] in
/-- The constructed local primitive satisfies all original output clauses. -/
theorem localPrimitive_output (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U)
    (ℓ : F →L[ℂ] ℂ) (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    LocalPrimitiveOutput (gamma U D ℓ f hf) := by
  intro x
  let O := liftDomain U f hf x
  let s := localLift U f hf x
  have hs := localLift_holomorphic U f hf x
  let h : O → ℂ := ℓ ∘ s
  have hh : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h := ℓ.contMDiff.comp hs
  refine ⟨O, mem_liftDomain U f hf x, h, hh, ?_,
    realPrimitive_pluriharmonic h hh, fun y => asCovector_canonicalDC _ y⟩
  have heq := localLift_projection U f hf x
  change DifferentialForm.pullback (fun y : O => (y : M)) contMDiff_subtype_val
    (DifferentialForm.pullback f (real_smooth_of_holomorphic hf) (torusRealForm U D ℓ)) = _
  rw [← DifferentialForm.pullback_comp]
  change U.projection ∘ s = f ∘ (fun y : O => (y : M)) at heq
  have hmaps :
      (⟨U.projection ∘ s, D.realLocalDiffeomorph.contMDiff.comp
        (real_smooth_of_holomorphic hs)⟩ : C^∞⟮𝓘(ℝ, E), O; 𝓘(ℝ, F), T⟯) =
      ⟨f ∘ (fun y : O => (y : M)),
        (real_smooth_of_holomorphic hf).comp contMDiff_subtype_val⟩ :=
    Subtype.ext heq
  have hp := congrArg
    (fun p : C^∞⟮𝓘(ℝ, E), O; 𝓘(ℝ, F), T⟯ =>
      DifferentialForm.pullbackMap p (torusRealForm U D ℓ)) hmaps
  change DifferentialForm.pullback (U.projection ∘ s) _ _ =
    DifferentialForm.pullback (f ∘ (fun y : O => (y : M))) _ _ at hp
  rw [← hp]
  rw [DifferentialForm.pullback_comp (IN := 𝓘(ℝ, F)) s
    (real_smooth_of_holomorphic hs) U.projection D.realLocalDiffeomorph.contMDiff,
    torusRealForm_pullback]
  change DifferentialForm.pullback s (real_smooth_of_holomorphic hs)
    (dFunction (linearRealPrimitive ℓ)) = _
  rw [pullback_dFunction]
  rfl

end HolomorphicPullbackHarmonic

end HarmonicLocalLiftProofInput

-- BEGIN HarmonicLocalToGlobalProof
-- Input SHA256 6c8c461891ea8ef622a1788e8b066fbd8dd9d0bb8806b194f5deb3134181fb01
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Global harmonicity follows from actual open-restriction identities. -/
noncomputable section HarmonicLocalToGlobalProofInput
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

/-- Local pluriharmonic primitives give the original global harmonic one-form. -/
theorem harmonic_from_local_primitives
    (α : DifferentialForm 𝓘(ℝ, E) M 1)
    (hd : DifferentialForm.exteriorDerivative α = 0)
    (hloc : LocalPrimitiveOutput α) : HarmonicOutput α := by
  refine ⟨hd, ?_⟩
  intro g hg hc
  have hdelta : deltaOne g α = fun _ => 0 := by
    funext x
    obtain ⟨O, hx, h, hh, heq, hpluri, _⟩ := hloc x
    let y : O := ⟨x, hx⟩
    obtain ⟨hherm, hclosed, hδ⟩ := openRestrictionContract (E := E) (M := M) g O
    have hz := (differential_of_pluriharmonic (g.restrictOpen O)
      (hherm hg) (hclosed hc) (realPrimitive h hh) hpluri).2.1 y
    rw [← heq, hδ] at hz
    exact hz
  have hheat (x : M) : hodgeHeat g α x = 0 := by
    rw [hodgeHeat, hdelta, hd, deltaTwo_zero, mvfderiv_const]
    simp
  refine ⟨fun x => congrFun hdelta x, hheat, ?_⟩
  intro x
  have h := (hodgeHeat_eq_roughHeat g α x).symm.trans (hheat x)
  exact sub_eq_zero.mp h

end HolomorphicPullbackHarmonic

end HarmonicLocalToGlobalProofInput

-- BEGIN HarmonicFlatMetricProof
-- Input SHA256 74214c1ccef9afb3b3877bf2840ef009e6a6bf88d714c017c835d7c0ed296193
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Descend the original Euclidean metric through the given additive covering. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicFlatMetricProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uF uT
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

/-- Translation preserves the original Euclidean metric. -/
theorem euclideanMetric_modelTranslation (c : F) :
    Diffeomorph.pullbackMetric (euclideanMetric (E := F)) (modelTranslation c) =
      euclideanMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [Diffeomorph.pullbackMetric_inner]
  erw [euclideanMetric_inner, euclideanMetric_inner,
    mfderiv_modelTranslation, mfderiv_modelTranslation]
  rfl

omit [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- Metric descent is compatible along every pair of points in the same covering fiber. -/
theorem euclideanMetric_fiberCompatible (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) :
    metricFiberCompatible (euclideanMetric (E := F)) U.projection D.realLocalDiffeomorph := by
  intro x y h
  obtain ⟨c, rfl⟩ : ∃ c, x = y + c := ⟨x - y, by abel⟩
  have hzero : U.projection c = 0 := by
    rw [map_add] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hcomp : U.projection ∘ (modelTranslation c : F → F) = U.projection := by
    funext z
    change U.projection (z + c) = U.projection z
    rw [map_add, hzero, add_zero]
  exact localPushInner_eq_of_fiber_preserving_isometry (euclideanMetric (E := F))
    U.projection D.realLocalDiffeomorph (modelTranslation c) hcomp
    (euclideanMetric_modelTranslation c) y

/-- The actual smooth descended metric on the original target atlas. -/
def flatMetric (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) :
    SmoothRiemannianMetric 𝓘(ℝ, F) T :=
  descendedMetric (euclideanMetric (E := F)) U.projection D.realLocalDiffeomorph
    U.surjective (euclideanMetric_fiberCompatible U D)

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The given covering pulls the descended metric back to the original inner product. -/
theorem flatMetric_cover_inner (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (z v w : F) :
    (flatMetric U D).inner (U.projection z)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z v)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z w) = inner ℝ v w := by
  have h := congrArg (fun g : SmoothRiemannianMetric 𝓘(ℝ, F) F => g.inner z v w)
    (localPullMetric_descendedMetric (euclideanMetric (E := F)) U.projection
      D.realLocalDiffeomorph U.surjective (euclideanMetric_fiberCompatible U D))
  erw [localPullMetric_inner, euclideanMetric_inner] at h
  exact h

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- Every tangent vector has the literal inverse-derivative norm in the contract. -/
theorem flatMetric_inner_self (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (y : T) (v : TangentSpace 𝓘(ℝ, F) y) :
    (flatMetric U D).inner y v v = U.flatNormSq D y v := by
  have he (z : F) (y : T) (h : U.projection z = y) (w : F) :
      (flatMetric U D).inner y
        ((h ▸ D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z) w)
        ((h ▸ D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z) w) =
        ‖w‖ ^ 2 := by
    subst y
    exact (flatMetric_cover_inner U D z w w).trans (real_inner_self_eq_norm_sq w)
  let A : F ≃L[ℝ] TangentSpace 𝓘(ℝ, F) y := (U.surjective y).choose_spec ▸
    D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (U.liftPoint y)
  have hp := he (U.liftPoint y) y (U.surjective y).choose_spec (A.symm v)
  change (flatMetric U D).inner y (A (A.symm v)) (A (A.symm v)) = ‖A.symm v‖ ^ 2 at hp
  rw [A.apply_symm_apply] at hp
  exact hp

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The transported norm agrees with the original norm on every covering tangent. -/
theorem flatNormSq_cover (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (z v : F) :
    U.flatNormSq D (U.projection z)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z v) = ‖v‖ ^ 2 := by
  rw [← flatMetric_inner_self, flatMetric_cover_inner, real_inner_self_eq_norm_sq]

end HolomorphicPullbackHarmonic

end HarmonicFlatMetricProofInput

-- BEGIN HarmonicFlatKahlerProof
-- Input SHA256 32aa92c5cff18a96ba5d036f09da8791057aa4df4c324aa9f9d8c288ab5c0a77
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Kähler compatibility and closedness for the actual descended Euclidean metric. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicFlatKahlerProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open ComplexDifferential.CanonicalKahler
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uF uT
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ F] in
/-- Multiplication by i preserves the original real inner product. -/
theorem inner_I_smul (v w : F) :
    inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w := by
  simp [real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right]

omit [FiniteDimensional ℂ F] in
/-- The original Euclidean metric in every finite complex dimension is Hermitian. -/
theorem euclideanMetric_hermitian : Hermitian (euclideanMetric (E := F)) := by
  intro z v w
  change F at v w
  erw [canonicalJ_model, canonicalJ_model, euclideanMetric_inner, euclideanMetric_inner]
  exact inner_I_smul v w

/-- The actual Euclidean fundamental form is closed in every finite complex dimension. -/
theorem euclideanMetric_fundamental_closed :
    DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm (euclideanMetric (E := F))) = 0 := by
  apply ContMDiffSection.ext
  intro z
  ext v
  change Fin 3 → F at v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  erw [exteriorDerivative_model _ euclideanMetric_hermitian]
  change (fderiv ℝ (fun _ : F => inner ℝ (Complex.I • (v 1 : F)) (v 2 : F)) z)
      (v 0 : F) +
    (fderiv ℝ (fun _ : F => inner ℝ (Complex.I • (v 2 : F)) (v 0 : F)) z)
      (v 1 : F) +
    (fderiv ℝ (fun _ : F => inner ℝ (Complex.I • (v 0 : F)) (v 1 : F)) z)
      (v 2 : F) = 0
  simp only [fderiv_const_apply]
  change (0 : ℝ) + 0 + 0 = 0
  simp only [zero_add]

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The descended metric is Hermitian for the original target complex structure. -/
theorem flatMetric_hermitian (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) : Hermitian (flatMetric U D) := by
  have hf (z a b : F) :
      (flatMetric U D).inner (U.projection z)
        (ComplexManifold.canonicalRealTangentJ (U.projection z)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z a))
        (ComplexManifold.canonicalRealTangentJ (U.projection z)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z b)) =
      (flatMetric U D).inner (U.projection z)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z a)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z b) := by
    have hhol : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection z :=
      U.localBiholomorph.contMDiff.mdifferentiableAt (by simp)
    have hJa := ComplexManifold.canonicalRealTangentJ_mfderiv
      (E := F) (F := F) (M := F) (N := T) hhol a
    have hJb := ComplexManifold.canonicalRealTangentJ_mfderiv
      (E := F) (F := F) (M := F) (N := T) hhol b
    have he : inner ℝ (ComplexManifold.canonicalRealTangentJ z a)
        (ComplexManifold.canonicalRealTangentJ z b) = inner ℝ a b := by
      erw [canonicalJ_model z a, canonicalJ_model z b]
      exact inner_I_smul (F := F) a b
    exact (congrArg₂ (fun v w : TangentSpace 𝓘(ℝ, F) (U.projection z) =>
      (flatMetric U D).inner (U.projection z) v w) hJa.symm hJb.symm).trans
      ((flatMetric_cover_inner U D z _ _).trans
        (he.trans (flatMetric_cover_inner U D z a b).symm))
  intro y v w
  obtain ⟨z, rfl⟩ := U.surjective y
  let A : F ≃L[ℝ] TangentSpace 𝓘(ℝ, F) (U.projection z) :=
    D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z
  have hp := hf z (A.symm v) (A.symm w)
  change (flatMetric U D).inner (U.projection z)
      (ComplexManifold.canonicalRealTangentJ (U.projection z) (A (A.symm v)))
      (ComplexManifold.canonicalRealTangentJ (U.projection z) (A (A.symm w))) =
    (flatMetric U D).inner (U.projection z) (A (A.symm v)) (A (A.symm w)) at hp
  rw [A.apply_symm_apply, A.apply_symm_apply] at hp
  exact hp

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The covering pulls back the literal fundamental form to the Euclidean one. -/
theorem flatMetric_fundamental_pullback (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) :
    DifferentialForm.pullback U.projection D.realLocalDiffeomorph.contMDiff
      (ComplexManifold.canonicalFundamentalForm (flatMetric U D)) =
      ComplexManifold.canonicalFundamentalForm (euclideanMetric (E := F)) := by
  apply ContMDiffSection.ext
  intro z
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hvec : (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z (![v 0, v 1] i)) =
      ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z (v 0),
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z (v 1)] := by
    ext i
    fin_cases i <;> rfl
  simp only [DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hvec]
  erw [ComplexManifold.canonicalFundamentalForm_apply _ (flatMetric_hermitian U D),
    ComplexManifold.canonicalFundamentalForm_apply _ euclideanMetric_hermitian,
    ← ComplexManifold.canonicalRealTangentJ_mfderiv
      (U.localBiholomorph.contMDiff.mdifferentiableAt (by simp)), flatMetric_cover_inner,
    euclideanMetric_inner]
  rfl

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- Closedness descends along the genuine local biholomorphic covering. -/
theorem flatMetric_fundamental_closed (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) :
    DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm (flatMetric U D)) = 0 := by
  apply DifferentialForm.pullback_injective U.projection D.realLocalDiffeomorph.contMDiff
    U.surjective
    (fun z => (D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z).surjective)
  rw [DifferentialForm.exteriorDerivative_pullback, flatMetric_fundamental_pullback,
    euclideanMetric_fundamental_closed]
  ext x v
  simp [DifferentialForm.pullback_apply]

end HolomorphicPullbackHarmonic

end HarmonicFlatKahlerProofInput

-- BEGIN HarmonicComplexDerivativeProof
-- Input SHA256 320a8659beb9b8cd4a667332f6fe7c66550f3669b4db01b4a25ca79e13c1a7cb
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Real scalar restriction and actual complex cotangent differentials. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicComplexDerivativeProofInput
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uN
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ, F) ∞ N]
private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ N := ComplexManifold.realIsManifold

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ N] in
/-- The original real derivative is the restriction of the original complex derivative. -/
theorem mfderiv_real_complex_apply (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x v := by
  have hc := hf.mdifferentiableAt (by simp) (x := x)
  have hr := ComplexManifold.mdifferentiableAt_real_of_complex hc
  let H : E → F := fun y => chartAt F (f x) (f ((chartAt E x).symm y))
  have hH : DifferentiableAt ℂ H (chartAt E x x) := by
    simpa only [H, mfld_simps, differentiableWithinAt_univ, Function.comp_def] using
      hc.differentiableWithinAt_writtenInExtChartAt
  simp only [mfderiv, hc, hr, ↓reduceIte, mfld_simps, fderivWithin_univ]
  exact congrArg (fun A : E →L[ℝ] F => A v) (hH.fderiv_restrictScalars ℝ)

/-- A holomorphic scalar function has a holomorphic differential in the actual cotangent bundle. -/
theorem holomorphic_differential_at (h : M → ℂ) (x : M)
    (hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ h x) :
    ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, E →L[ℂ] ℂ)) ∞
      (fun x => (⟨x, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) h x⟩ :
        TotalSpace (E →L[ℂ] ℂ) (fun x : M => TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ))) x := by
  erw [contMDiffAt_section]
  have hd := hh.mfderiv_const (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards with y
  simp only [hom_trivializationAt_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, id_eq,
    TangentBundle.continuousLinearMapAt_model_space,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

end HolomorphicPullbackHarmonic

end HarmonicComplexDerivativeProofInput

-- BEGIN HarmonicCovectorProof
-- Input SHA256 d4dc92bb5bb60622175e429eca27ad8159f8a0f35a54f80411b92efbb1029869
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! The actual complex covector has its literal constant covering coefficient. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicCovectorProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uF uT
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] [AddCommGroup T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
private theorem cast_covector_model {x y : T} (h : x = y)
    (A : TangentSpace 𝓘(ℂ, F) x →L[ℂ] ℂ) :
    (show F →L[ℂ] ℂ from (show TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ from h ▸ A)) =
      (show F →L[ℂ] ℂ from A) := by
  subst y
  rfl

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- Unfold the original chosen-lift definition in its actual preferred tangent coordinates. -/
theorem theta_eq_chosen (U : TorusUniformization (F := F) (T := T))
    (ℓ : F →L[ℂ] ℂ) (y : T) :
    (U.theta ℓ y : F →L[ℂ] ℂ) =
      ℓ.comp (U.localBiholomorph.mfderivToContinuousLinearEquiv (by simp)
        (U.liftPoint y)).symm.toContinuousLinearMap := by
  exact cast_covector_model (U.surjective y).choose_spec _

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- Deck translation identifies the original complex derivatives over the same target point. -/
theorem projection_derivative_fiber (U : TorusUniformization (F := F) (T := T))
    (x y : F) (h : U.projection x = U.projection y) :
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection x : F →L[ℂ] F) =
      mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection y := by
  obtain ⟨c, rfl⟩ : ∃ c, x = y + c := ⟨x - y, by abel⟩
  have hzero : U.projection c = 0 := by
    rw [map_add] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hcomp : U.projection ∘ (fun z : F => z + c) = U.projection := by
    funext z
    simp only [Function.comp_apply, map_add, hzero, add_zero]
  have ht : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (fun z : F => z + c) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hd := mfderiv_comp y (U.localBiholomorph.contMDiff.mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp))
  rw [hcomp] at hd
  have htrans : mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun z : F => z + c) y =
      ContinuousLinearMap.id ℂ F := by
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    rfl
  change (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection y : F →L[ℂ] F) =
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection (y + c) : F →L[ℂ] F).comp
      (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun z : F => z + c) y) at hd
  erw [htrans, ContinuousLinearMap.comp_id] at hd
  exact hd.symm

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The original theta is independent of the chosen lift and has the full covering coefficient. -/
theorem theta_uniformized (U : TorusUniformization (F := F) (T := T))
    (ℓ : F →L[ℂ] ℂ) : UniformizedOneForm U ℓ (U.theta ℓ) := by
  intro z
  erw [theta_eq_chosen]
  have he :
      (U.localBiholomorph.mfderivToContinuousLinearEquiv (by simp)
        (U.liftPoint (U.projection z)) : F ≃L[ℂ] F) =
      U.localBiholomorph.mfderivToContinuousLinearEquiv (by simp) z := by
    ext v
    exact congrArg (fun A : F →L[ℂ] F => A v)
      (projection_derivative_fiber U _ z (U.surjective (U.projection z)).choose_spec)
  rw [he]
  ext v
  exact congrArg ℓ
    ((U.localBiholomorph.mfderivToContinuousLinearEquiv (by simp) z).symm_apply_apply v)

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- A covector is uniquely determined by its entire covering coefficient. -/
theorem uniformizedOneForm_unique (U : TorusUniformization (F := F) (T := T))
    (ℓ : F →L[ℂ] ℂ)
    (θ η : ∀ y : T, TangentSpace 𝓘(ℂ, F) y →L[ℂ] ℂ)
    (hθ : UniformizedOneForm U ℓ θ) (hη : UniformizedOneForm U ℓ η) : θ = η := by
  funext y
  obtain ⟨z, rfl⟩ := U.surjective y
  ext v
  obtain ⟨w, rfl⟩ :=
    (U.localBiholomorph.mfderivToContinuousLinearEquiv (by simp) z).surjective v
  exact congrArg (fun L : F →L[ℂ] ℂ => L w) ((hθ z).trans (hη z).symm)

end HolomorphicPullbackHarmonic

end HarmonicCovectorProofInput

-- BEGIN HarmonicThetaGeometryProof
-- Input SHA256 7dc05588c87f4594a7f59ee645602711ab83d1de67033bfa1184262f6985ce94
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Local holomorphic differentials realize the original theta section. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicThetaGeometryProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uF uT
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- On a genuine inverse-chart domain, theta is the actual differential of its linear potential. -/
theorem theta_eq_local_differential (U : TorusUniformization (F := F) (T := T))
    (ℓ : F →L[ℂ] ℂ) (z : F) (y : T) (hy : y ∈ (U.inverseChart z).source) :
    U.theta ℓ y = mfderiv 𝓘(ℂ, F) 𝓘(ℂ, ℂ) (ℓ ∘ U.inverseChart z) y := by
  let s := U.inverseChart z
  have hs : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ s y :=
    s.contMDiffOn_toFun.contMDiffAt (s.open_source.mem_nhds hy)
  have hπ : U.projection (s y) = y :=
    (U.localBiholomorph z).localInverse_right_inv hy
  have he : U.projection ∘ s =ᶠ[𝓝 y] id := by
    filter_upwards [s.open_source.mem_nhds hy] with q hq
    exact (U.localBiholomorph z).localInverse_right_inv hq
  have hid : (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (U.projection ∘ s) y : F →L[ℂ] F) =
      ContinuousLinearMap.id ℂ F := by
    have h := he.mfderiv_eq (I := 𝓘(ℂ, F)) (I' := 𝓘(ℂ, F))
    rw [mfderiv_id] at h
    exact h
  have hchain := mfderiv_comp y
    (U.localBiholomorph.contMDiff.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have hinv : (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection (s y) : F →L[ℂ] F).comp
      (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) s y) = ContinuousLinearMap.id ℂ F :=
    hchain.symm.trans hid
  have hcover := theta_uniformized U ℓ (s y)
  change (U.theta ℓ (U.projection (s y)) : F →L[ℂ] ℂ).comp
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection (s y)) = ℓ at hcover
  rw [hπ] at hcover
  have hc := congrArg
    (fun A : F →L[ℂ] ℂ => A.comp (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) s y)) hcover
  erw [ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.comp_id] at hc
  have hψ := mfderiv_comp y ((ℓ.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  erw [ContinuousLinearMap.mfderiv_eq] at hψ
  exact hc.trans hψ.symm

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- The original chosen-lift covector is a holomorphic section of the actual cotangent bundle. -/
theorem theta_holomorphic (U : TorusUniformization (F := F) (T := T))
    (ℓ : F →L[ℂ] ℂ) : HolomorphicCovector (U.theta ℓ) := by
  intro y
  let z := U.liftPoint y
  let s := U.inverseChart z
  have hy : y ∈ s.source := by
    change y ∈ (U.localBiholomorph (U.liftPoint y)).localInverse.source
    have hp : U.projection (U.liftPoint y) = y := (U.surjective y).choose_spec
    simpa only [hp] using
      (U.localBiholomorph (U.liftPoint y)).localInverse_mem_source
  have hs : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ s y :=
    s.contMDiffOn_toFun.contMDiffAt (s.open_source.mem_nhds hy)
  have hψ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (ℓ ∘ s) y :=
    ℓ.contMDiff.contMDiffAt.comp y hs
  apply (holomorphic_differential_at (ℓ ∘ s) y hψ).congr_of_eventuallyEq
  filter_upwards [s.open_source.mem_nhds hy] with q hq
  exact congrArg (fun L : TangentSpace 𝓘(ℂ, F) q →L[ℂ] ℂ =>
    (⟨q, L⟩ : TotalSpace (F →L[ℂ] ℂ)
      (fun q : T => TangentSpace 𝓘(ℂ, F) q →L[ℂ] ℂ)))
    (theta_eq_local_differential U ℓ z q hq)

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- Target translations are holomorphic by lifting them locally through the actual covering. -/
theorem torusTranslation_holomorphic (U : TorusUniformization (F := F) (T := T)) (a : T) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (fun y : T => a + y) := by
  intro y
  let z := U.liftPoint y
  let s := U.inverseChart z
  have hy : y ∈ s.source := by
    change y ∈ (U.localBiholomorph (U.liftPoint y)).localInverse.source
    have hp : U.projection (U.liftPoint y) = y := (U.surjective y).choose_spec
    simpa only [hp] using
      (U.localBiholomorph (U.liftPoint y)).localInverse_mem_source
  have hs : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ s y :=
    s.contMDiffOn_toFun.contMDiffAt (s.open_source.mem_nhds hy)
  have hadd : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞
      (fun q : T => U.liftPoint a + s q) y := contMDiffAt_const.add hs
  have hout := U.localBiholomorph.contMDiff.contMDiffAt.comp y hadd
  apply hout.congr_of_eventuallyEq
  filter_upwards [s.open_source.mem_nhds hy] with q hq
  change a + q = U.projection (U.liftPoint a + s q)
  have ha : U.projection (U.liftPoint a) = a := (U.surjective a).choose_spec
  have hq' : U.projection (s q) = q :=
    (U.localBiholomorph z).localInverse_right_inv hq
  rw [map_add, ha, hq']

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [IsManifold 𝓘(ℂ, F) ∞ T] in
/-- The actual covector is invariant under the actual target translations. -/
theorem theta_translationInvariant (U : TorusUniformization (F := F) (T := T))
    (ℓ : F →L[ℂ] ℂ) : TranslationInvariant (U.theta ℓ) := by
  intro a y
  let σ : ∀ q : T, TangentSpace 𝓘(ℂ, F) q →L[ℂ] ℂ := fun q =>
    (U.theta ℓ (a + q)).comp (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun t : T => a + t) q)
  have hσ : UniformizedOneForm U ℓ σ := by
    intro z
    let b := U.liftPoint a
    have hb : U.projection b = a := (U.surjective a).choose_spec
    have he : (fun t : T => a + t) ∘ U.projection =
        U.projection ∘ (fun w : F => b + w) := by
      funext w
      simp only [Function.comp_apply, map_add, hb]
    have ht : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (fun w : F => b + w) :=
      (contDiff_const.add contDiff_id).contMDiff
    have hd :
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun t : T => a + t) (U.projection z) :
          F →L[ℂ] F).comp (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection z) =
        mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection (b + z) := by
      rw [← mfderiv_comp z ((torusTranslation_holomorphic U a).mdifferentiableAt (by simp))
        (U.localBiholomorph.contMDiff.mdifferentiableAt (by simp)), he]
      rw [mfderiv_comp z (U.localBiholomorph.contMDiff.mdifferentiableAt (by simp))
        (ht.mdifferentiableAt (by simp))]
      have hshift : mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun w : F => b + w) z =
          ContinuousLinearMap.id ℂ F := by
        rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
        rfl
      erw [hshift, ContinuousLinearMap.comp_id]
    change ((U.theta ℓ (a + U.projection z) : F →L[ℂ] ℂ).comp
      (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (fun t : T => a + t) (U.projection z))).comp
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) U.projection z) = ℓ
    erw [ContinuousLinearMap.comp_assoc, hd]
    have hp : a + U.projection z = U.projection (b + z) := by rw [map_add, hb]
    rw [hp]
    exact theta_uniformized U ℓ (b + z)
  exact congrFun (uniformizedOneForm_unique U ℓ σ (U.theta ℓ) hσ
    (theta_uniformized U ℓ)) y

end HolomorphicPullbackHarmonic

end HarmonicThetaGeometryProofInput

-- BEGIN HarmonicTargetProof
-- Input SHA256 ae2504946eee3bfcf4d4878de7f6a0152af7853277d2435aed4d03500bcfa25d
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Produce all target geometry and identify its original real form. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicTargetProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- The actual descended real form is the real part of the original complex covector. -/
theorem torusRealForm_eq_re_theta (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (ℓ : F →L[ℂ] ℂ) (y : T) (v : TangentSpace 𝓘(ℝ, F) y) :
    torusRealForm U D ℓ y ![v] = (U.theta ℓ y v).re := by
  have hr (z w : F) : torusRealForm U D ℓ (U.projection z)
      ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z w] = (ℓ w).re := by
    have hp := congrArg (fun a : DifferentialForm 𝓘(ℝ, F) F 1 => a z ![w])
      (torusRealForm_pullback U D ℓ)
    have hvec : (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z (![w] i)) =
        ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z w] := by
      ext i
      fin_cases i
      rfl
    simp only [DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      linearRealForm_apply] at hp
    erw [hvec] at hp
    exact hp
  have hc (z w : F) : U.theta ℓ (U.projection z)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z w) = ℓ w := by
    rw [mfderiv_real_complex_apply U.projection U.localBiholomorph.contMDiff z w]
    exact congrArg (fun A : F →L[ℂ] ℂ => A w) (theta_uniformized U ℓ z)
  obtain ⟨z, rfl⟩ := U.surjective y
  let A : F ≃L[ℝ] TangentSpace 𝓘(ℝ, F) (U.projection z) :=
    D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z
  have hp := hr z (A.symm v)
  have ht := hc z (A.symm v)
  change torusRealForm U D ℓ (U.projection z) ![A (A.symm v)] = (ℓ (A.symm v)).re at hp
  change U.theta ℓ (U.projection z) (A (A.symm v)) = ℓ (A.symm v) at ht
  rw [A.apply_symm_apply] at hp ht
  exact hp.trans (congrArg Complex.re ht.symm)

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- Produce the full original target geometry without assuming its contract. -/
theorem target_contract (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) :
    TargetContract U D := by
  refine ⟨torusTranslation_holomorphic U, ?_, flatNormSq_cover U D,
    flatMetric U D, flatMetric_hermitian U D, flatMetric_fundamental_closed U D,
    flatMetric_inner_self U D⟩
  intro ℓ
  exact ⟨theta_uniformized U ℓ, theta_holomorphic U ℓ, theta_translationInvariant U ℓ,
    torusRealForm_eq_re_theta U D ℓ⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M]
  [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- Original real pullback evaluation uses the literal complex manifold derivative. -/
theorem gamma_eq_re_theta (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) (ℓ : F →L[ℂ] ℂ) (f : M → T)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    gamma U D ℓ f hf x ![v] =
      (U.theta ℓ (f x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x v)).re := by
  have hvec : (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (![v] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v] := by
    ext i
    fin_cases i
    rfl
  simp only [gamma, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hvec]
  rw [torusRealForm_eq_re_theta, mfderiv_real_complex_apply f hf x v]

end HolomorphicPullbackHarmonic

end HarmonicTargetProofInput

-- BEGIN HarmonicBoundsProof
-- Input SHA256 8679084ec89fbf137e69f9de18b6c7573e7cb676f4767f119c4b37a4b8bdb170
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Bounds in the original metric, with finite volume used only for physical L2. -/
noncomputable section HarmonicBoundsProofInput
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M]
  [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- Pullback of the descended form is closed on the original source manifold. -/
theorem gamma_closed (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (ℓ : F →L[ℂ] ℂ)
    (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    DifferentialForm.exteriorDerivative (gamma U D ℓ f hf) = 0 := by
  rw [gamma, ← DifferentialForm.exteriorDerivative_pullback, torusRealForm_closed]
  ext x v
  simp [DifferentialForm.pullback_apply]

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- Evaluation follows from descent, including the transport to the original fiber. -/
theorem torusRealForm_inverse_apply (U : TorusUniformization (F := F) (T := T)) (D : DescentData U)
    (ℓ : F →L[ℂ] ℂ) (y : T) (v : TangentSpace 𝓘(ℝ, F) y) :
    torusRealForm U D ℓ y ![v] =
      (ℓ (((U.surjective y).choose_spec ▸
        D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
          (U.liftPoint y)).symm v)).re := by
  have hp (z : F) (y : T) (h : U.projection z = y) (w : F) :
      torusRealForm U D ℓ y
        ![(h ▸ D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z) w] =
        (ℓ w).re := by
    subst y
    have he := congrArg (fun a : DifferentialForm 𝓘(ℝ, F) F 1 => a z ![w])
      (torusRealForm_pullback U D ℓ)
    have hvec : (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z (![w] i)) =
        ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) U.projection z w] := by
      ext i
      fin_cases i
      rfl
    simp only [DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      linearRealForm_apply] at he
    erw [hvec] at he
    exact he
  let A : F ≃L[ℝ] TangentSpace 𝓘(ℝ, F) y := (U.surjective y).choose_spec ▸
    D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (U.liftPoint y)
  have he := hp (U.liftPoint y) y (U.surjective y).choose_spec (A.symm v)
  change torusRealForm U D ℓ y ![A (A.symm v)] = (ℓ (A.symm v)).re at he
  rw [A.apply_symm_apply] at he
  exact he

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- Bound evaluation using the complex operator norm and exact transported norm. -/
theorem torusRealForm_evaluation_sq_bound (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U)
    (ℓ : F →L[ℂ] ℂ) (y : T) (v : TangentSpace 𝓘(ℝ, F) y) :
    (torusRealForm U D ℓ y ![v]) ^ 2 ≤ ‖ℓ‖ ^ 2 * U.flatNormSq D y v := by
  rw [torusRealForm_inverse_apply]
  let w := ((U.surjective y).choose_spec ▸
    D.realLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (U.liftPoint y)).symm v
  have ha : |(ℓ w).re| ≤ ‖ℓ‖ * ‖w‖ :=
    (Complex.abs_re_le_norm (ℓ w)).trans (ℓ.le_opNorm w)
  have hs := mul_self_le_mul_self (abs_nonneg ((ℓ w).re)) ha
  simpa [TorusUniformization.flatNormSq, w, ← pow_two, sq_abs, mul_pow] using hs

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
  [T2Space M] in
/-- The comparison is evaluated on the actual physical orthonormal frame;
this proves a dimension-explicit bound without assuming bounded map energy. -/
theorem gamma_normSq_bound (U : TorusUniformization (F := F) (T := T)) (D : DescentData U)
    (ℓ : F →L[ℂ] ℂ) (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : ℝ)
    (hcomp : MetricComparison U D f g C) (x : M) :
    normSq g (gamma U D ℓ f hf) x ≤ physicalBoundConstant (E := E) ℓ C := by
  classical
  rw [normSq, covectorPair_eq_sum]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      (asCovector (gamma U D ℓ f hf) x (smoothOrthoFrame g x i x)) ^ 2 ≤ ‖ℓ‖ ^ 2 * C := by
    let v := smoothOrthoFrame g x i x
    have hv : g.inner x v v = 1 := by
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      simpa [v] using smoothOrthoFrame_orthonormal_at_center g x i i
    have he : asCovector (gamma U D ℓ f hf) x v =
        torusRealForm U D ℓ (f x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v] := by
      rw [asCovector_apply]
      change torusRealForm U D ℓ (f x)
        (fun _ : Fin 1 => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) = _
      congr 1
      ext i
      fin_cases i
      rfl
    rw [he]
    exact (torusRealForm_evaluation_sq_bound U D ℓ (f x) _).trans
      (mul_le_mul_of_nonneg_left (by simpa [hv] using hcomp x v) (sq_nonneg ‖ℓ‖))
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E),
        (asCovector (gamma U D ℓ f hf) x (smoothOrthoFrame g x i x)) ^ 2 := by
      simp only [pow_two]
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖ℓ‖ ^ 2 * C :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = physicalBoundConstant (E := E) ℓ C := by
      simp [physicalBoundConstant, mul_assoc]

/-- Bounded original covector length is L² under finite original volume. -/
theorem bounded_physical_memLp [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : DifferentialForm 𝓘(ℝ, E) M 1)
    (B : ℝ) (hB : ∀ x, normSq g α x ≤ B)
    (hvol : riemannianVolumeMeasure 𝓘(ℝ, E) M g univ < (⊤ : ENNReal)) :
    MemLp (fun x => PengPhysicalPoincarePrimitive.covectorLength g x (asCovector α x))
      2 (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := ⟨hvol⟩
  obtain ⟨q, hq, _⟩ := spatialNormIdentity g α
  have hn : Continuous (normSq g α) := (funext hq) ▸ q.contMDiff.continuous
  have hl : Continuous (fun x =>
      PengPhysicalPoincarePrimitive.covectorLength g x (asCovector α x)) := hn.sqrt
  apply MemLp.of_bound hl.aestronglyMeasurable (Real.sqrt B)
  exact Filter.Eventually.of_forall fun x => by
    change ‖Real.sqrt (normSq g α x)‖ ≤ Real.sqrt B
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hB x)

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- The explicit metric comparison gives physical L2 when the volume is finite. -/
theorem gamma_finiteVolume [SigmaCompactSpace M]
    (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) (ℓ : F →L[ℂ] ℂ)
    (f : M → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    FiniteVolumeOutput U D ℓ f (gamma U D ℓ f hf) := by
  intro g C _hC hcomp hvol
  exact bounded_physical_memLp g _ _ (gamma_normSq_bound U D ℓ f hf g C hcomp) hvol

end HolomorphicPullbackHarmonic

end HarmonicBoundsProofInput

-- BEGIN HarmonicDecompositionProof
-- Input SHA256 42cfc251db7b5b23ee68337a1ca9811f13c9cc595786e062cd49255269f2fb7d
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! The supplied decomposition consumes the accepted original physical Poincare theorem.
It does not construct a global primitive or assert a minimal form domain. -/
noncomputable section HarmonicDecompositionProofInput
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ F] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] in
/-- Approximate the supplied global decomposition using the physical scalar theorem. -/
theorem decomposition_consumer (U : TorusUniformization (F := F) (T := T))
    (D : DescentData U) :
    DecompositionConsumer (E := E) (M := M) U D := by
  intro hN ℓ f hf g C hC hcomp hScalar hgeo u G hpair henergy
  have hb (x : M) : PengPhysicalPoincarePrimitive.covectorLength g x
      (PengPhysicalPoincarePrimitive.formCovector (gamma U D ℓ f hf) x) ≤
      Real.sqrt (physicalBoundConstant (E := E) ℓ C) := by
    change Real.sqrt (normSq g (gamma U D ℓ f hf) x) ≤ _
    exact Real.sqrt_le_sqrt ((hN.2 ℓ f hf).2.2.1 g C hC hcomp x)
  obtain ⟨hmem, v, αn, hv, heq, hclosed, _hbounded, hconv⟩ :=
    PengPhysicalPoincarePrimitive.closedFormApproximation g hScalar hgeo u G hpair henergy
      (gamma U D ℓ f hf) (hN.2 ℓ f hf).2.1.1 ⟨_, hb⟩
  exact ⟨hmem, v, αn, hv, heq, hclosed, hconv⟩

end HolomorphicPullbackHarmonic

end HarmonicDecompositionProofInput

-- BEGIN HarmonicFamilyProof
-- Input SHA256 b2c55831b0519fc61d54f89f68b0d5590db7be9db73d2f7619f76924867a628c
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Assemble the exact six reviewed contracts without introducing target premises. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicFamilyProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
private local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
private local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : IsManifold 𝓘(ℝ, F) ∞ T := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The constructed physical gamma satisfies every original native output. -/
theorem native_contract (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) :
    NativeContract (E := E) (M := M) U D := by
  refine ⟨target_contract U D, ?_⟩
  intro ℓ f hf
  have hl := localPrimitive_output U D ℓ f hf
  exact ⟨hl, harmonic_from_local_primitives _ (gamma_closed U D ℓ f hf) hl,
    (fun g C _hC hcomp x => gamma_normSq_bound U D ℓ f hf g C hcomp x),
    gamma_finiteVolume U D ℓ f hf⟩

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- A supplied original complex covector gives exactly the same produced physical one-form. -/
theorem original_contract (U : TorusUniformization (F := F) (T := T)) (D : DescentData U) :
    OriginalContract (E := E) (M := M) U D := by
  intro ℓ θ hθ f hf
  have he : θ = U.theta ℓ :=
    uniformizedOneForm_unique U ℓ θ (U.theta ℓ) hθ (theta_uniformized U ℓ)
  refine ⟨gamma U D ℓ f hf, ?_, rfl, (native_contract U D).2 ℓ f hf⟩
  intro x v
  rw [he]
  exact gamma_eq_re_theta U D ℓ f hf x v

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The descent packet and all six exact native contracts are produced unconditionally. -/
theorem complete_native_family (U : TorusUniformization (F := F) (T := T)) :
    CompleteNativeFamily (E := E) (M := M) U := by
  let D := descentData U
  exact ⟨D, target_contract U D, openRestrictionContract,
    native_contract U D, original_contract U D, decomposition_consumer U D⟩

end HolomorphicPullbackHarmonic

end HarmonicFamilyProofInput

-- BEGIN HarmonicSquareCoefficientsProof
-- Input SHA256 8765fed8b5b2214b59446c14d0f1bd3ffcf13fc26fadbd3bcc475a8259f060c4
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Actual period-one and quadratic coefficients on the original square quotient torus. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicSquareCoefficientsProofInput
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.Models
open FCapacityNineConsumers

private local instance : AddCommGroup SquareTorus :=
  inferInstanceAs (AddCommGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : IsTopologicalAddGroup SquareTorus :=
  inferInstanceAs (IsTopologicalAddGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : CompactSpace SquareTorus := square_torus_topology.1
private local instance : T2Space SquareTorus := square_torus_topology.2.1
private local instance : ChartedSpace ℂ SquareTorus := squareTorusCharts
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := squareTorus_isManifold
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold

/-- Every covering tangent has the original real identity coefficient. -/
theorem squareOneForm_proj (D : DescentData squareUniformization) (z v : ℂ) :
    squareOneForm D (SquareTorus.proj z) ![v] = v.re := by
  have hp := congrArg (fun a : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1 => a z ![v])
    (torusRealForm_pullback squareUniformization D (ContinuousLinearMap.id ℂ ℂ))
  have hvec : (fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) squareUniformization.projection z
      (![v] i)) = ![v] := by
    ext i
    fin_cases i
    exact mfderiv_squareTorus_proj z v
  simp only [DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    linearRealForm_apply, ContinuousLinearMap.id_apply] at hp
  erw [hvec] at hp
  exact hp

/-- The original quotient identifies the endpoints of the real unit segment. -/
theorem squareLoop_closed : squareLoop 0 = squareLoop 1 := by
  change ((↑((0 : ℂ).re), ↑((0 : ℂ).im)) :
    AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) =
    ((↑((1 : ℂ).re), ↑((1 : ℂ).im)) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
  simp [AddCircle.coe_period]

/-- The actual manifold tangent of the loop is the real unit tangent. -/
theorem squareLoop_tangent (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) squareLoop t (1 : ℝ) = (1 : ℂ) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj (t : ℂ) :=
    squareTorus_proj_isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have hof : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofReal t Complex.ofRealCLM :=
    hasMFDerivAt_iff_hasFDerivAt.mpr Complex.ofRealCLM.hasFDerivAt
  rw [show squareLoop = SquareTorus.proj ∘ Complex.ofReal from rfl]
  erw [mfderiv_comp t hp hof.mdifferentiableAt]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj (t : ℂ)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofReal t (1 : ℝ)) = (1 : ℂ)
  erw [hof.mfderiv]
  exact mfderiv_squareTorus_proj (t : ℂ) 1

/-- The actual one-form has period one along the actual closed loop. -/
theorem square_period_one (D : DescentData squareUniformization) :
    (∫ t in (0 : ℝ)..1, squareOneForm D (squareLoop t)
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) squareLoop t (1 : ℝ)]) = 1 := by
  have hi (t : ℝ) : squareOneForm D (squareLoop t)
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) squareLoop t (1 : ℝ)] = 1 := by
    erw [squareLoop_tangent]
    exact squareOneForm_proj D (t : ℂ) 1
  simp only [hi]
  erw [intervalIntegral.integral_const]
  norm_num
  rfl

/-- Identity pullback, nonzero coefficient and period on the original quotient. -/
theorem identity_torus (D : DescentData squareUniformization) : IdentityTorusContract D := by
  refine ⟨?_, torusRealForm_closed _ D _, squareOneForm_proj D,
    ?_, squareLoop_closed, square_period_one D⟩
  · ext x v
    simp [gamma, squareOneForm, DifferentialForm.pullback_apply, mfderiv_id]
  · simpa using squareOneForm_proj D 0 1

/-- The projected quadratic map is holomorphic in the original torus atlas. -/
theorem quadraticMap_holomorphic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ quadraticMap :=
  squareUniformization.localBiholomorph.contMDiff.comp (contDiff_id.pow 2).contMDiff

/-- Evaluate the literal quadratic pullback on its actual manifold derivative. -/
theorem quadraticForm_eval (D : DescentData squareUniformization) (z v : ℂ) :
    quadraticForm D z ![v] = squareOneForm D (quadraticMap z)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) quadraticMap z v] := by
  have hvec : (fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) quadraticMap z (![v] i)) =
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) quadraticMap z v] := by
    ext i
    fin_cases i
    rfl
  simp only [quadraticForm, gamma, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  erw [hvec]
  rfl

/-- The original pullback coefficient is the varying real part of 2z dz. -/
theorem quadraticForm_apply (D : DescentData squareUniformization) (z v : ℂ) :
    quadraticForm D z ![v] = (2 * z * v).re := by
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) quadraticMap z v = (2 * z * v : ℂ) := by
    have hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj (z ^ 2) :=
      squareTorus_proj_isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
    have hq : HasFDerivAt (fun w : ℂ => w ^ 2)
        (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ) z := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) z).mul (hasFDerivAt_id (𝕜 := ℝ) z)
      change HasFDerivAt (fun w : ℂ => w * w)
        (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ) z at h
      simpa only [pow_two] using h
    have hqm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w ^ 2) z
        (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hq
    rw [show quadraticMap = SquareTorus.proj ∘ (fun w : ℂ => w ^ 2) from rfl]
    erw [mfderiv_comp z hp hqm.mdifferentiableAt]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SquareTorus.proj (z ^ 2)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w ^ 2) z v) = _
    erw [hqm.mfderiv, mfderiv_squareTorus_proj]
    change z * v + z * v = 2 * z * v
    ring
  rw [quadraticForm_eval]
  erw [hd]
  exact squareOneForm_proj D (z ^ 2) (2 * z * v)

/-- Both the coefficient and the actual projected quadratic map are nonconstant. -/
theorem nonconstant_pullback (D : DescentData squareUniformization) :
    NonconstantPullbackContract D := by
  refine ⟨quadraticMap_holomorphic, quadraticForm_apply D, ?_, ?_, ?_⟩
  · simp [quadraticForm_apply]
  · norm_num [quadraticForm_apply]
  · rintro ⟨y, hy⟩
    have hv := quadraticForm_apply D 1 1
    rw [quadraticForm_eval] at hv
    rw [hy, mfderiv_const] at hv
    norm_num at hv
    change squareOneForm D y ![(0 : ℂ)] = (2 : ℝ) at hv
    have hz : squareOneForm D y ![(0 : ℂ)] = 0 :=
      (squareOneForm D y).toAlternatingMap.map_coord_zero 0 rfl
    linarith

end HolomorphicPullbackHarmonic.Models

end HarmonicSquareCoefficientsProofInput

-- BEGIN HarmonicDegenerateModelsProof
-- Input SHA256 39baf83dbb9dcee24973e38eafb13c3a8d0929aeb1c6a1d5f89d13c94d6f4a4b
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Separate actual inhabited rank-zero and Empty carriers. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicDegenerateModelsProofInput
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.Models
private local instance : InnerProductSpace ℝ PointModel :=
  InnerProductSpace.rclikeToReal ℂ PointModel

/-- The actual inhabited rank-zero covering has zero form and its Euclidean Kähler metric. -/
theorem inhabited_rank_zero (D : DescentData pointUniformization) : PointContract D := by
  refine ⟨⟨0⟩, by simp, ?_, euclideanMetric_hermitian,
    euclideanMetric_fundamental_closed⟩
  ext x v
  change Fin 1 → PointModel at v
  have hv : v = 0 := Subsingleton.elim _ _
  erw [hv]
  exact (torusRealForm pointUniformization D 0 x).map_zero

section EmptyModel
open FCapacityNineConsumers
private local instance : AddCommGroup SquareTorus :=
  inferInstanceAs (AddCommGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : IsTopologicalAddGroup SquareTorus :=
  inferInstanceAs (IsTopologicalAddGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : CompactSpace SquareTorus := square_torus_topology.1
private local instance : T2Space SquareTorus := square_torus_topology.2.1
private local instance : ChartedSpace ℂ SquareTorus := squareTorusCharts
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := squareTorus_isManifold
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
private local instance : TopologicalSpace Empty := ⊥
private local instance : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold

/-- The literal Empty model is covered independently of the inhabited rank-zero model. -/
theorem empty_original_manifold (D : DescentData squareUniformization) : EmptyContract D := by
  refine ⟨(fun x => nomatch x), ?_, ?_, (fun x => nomatch x)⟩
  · ext x
    exact x.elim
  · ext x
    exact x.elim
end EmptyModel

end HolomorphicPullbackHarmonic.Models

end HarmonicDegenerateModelsProofInput

-- BEGIN HarmonicMetricModelsProof
-- Input SHA256 e3e5bd439e558d0fe67194c89c86c637a1d01f0c127047c76754cdc5a926f13b
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! The actual torus metric, finite physical volume and Euclidean quadratic harmonic model. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicMetricModelsProofInput
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic.Models
open FCapacityNineConsumers
private local instance : AddCommGroup SquareTorus :=
  inferInstanceAs (AddCommGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : IsTopologicalAddGroup SquareTorus :=
  inferInstanceAs (IsTopologicalAddGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : CompactSpace SquareTorus := square_torus_topology.1
private local instance : T2Space SquareTorus := square_torus_topology.2.1
private local instance : ChartedSpace ℂ SquareTorus := squareTorusCharts
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := squareTorus_isManifold
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
private local instance : MeasurableSpace SquareTorus := borel SquareTorus
private local instance : BorelSpace SquareTorus := ⟨rfl⟩

/-- The identity map satisfies C=1 in the actual descended torus metric. -/
theorem square_metric_comparison (D : DescentData squareUniformization) :
    MetricComparison squareUniformization D id (flatMetric squareUniformization D) 1 := by
  intro x v
  simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, one_mul] using
    le_of_eq (flatMetric_inner_self squareUniformization D x v).symm

/-- The same nonzero torus form has the original flat metric, finite volume and physical L2. -/
theorem square_metric_model (D : DescentData squareUniformization) : SquareMetricContract D := by
  let g := flatMetric squareUniformization D
  have hg : ComplexDifferential.CanonicalKahler.Hermitian g :=
    flatMetric_hermitian squareUniformization D
  have hgclosed : DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm g) = 0 :=
    flatMetric_fundamental_closed squareUniformization D
  have hc : DifferentialForm.exteriorDerivative (squareOneForm D) = 0 :=
    torusRealForm_closed squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
  have heq := (identity_torus D).1
  have hl := localPrimitive_output squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
    id contMDiff_id
  rw [heq] at hl
  have hh := harmonic_from_local_primitives (squareOneForm D) hc hl
  have hcomp := square_metric_comparison D
  have hvol : riemannianVolumeMeasure 𝓘(ℝ, ℂ) SquareTorus g univ < (⊤ : ENNReal) := by
    let : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, ℂ) SquareTorus g) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    exact measure_lt_top _ _
  have hb : ∀ x, normSq g (squareOneForm D) x ≤
      physicalBoundConstant (E := ℂ) (ContinuousLinearMap.id ℂ ℂ) 1 := by
    intro x
    have h := gamma_normSq_bound squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
      id contMDiff_id g 1 hcomp x
    rwa [heq] at h
  have ho := hh.2 g hg hgclosed
  exact ⟨g, hg, hgclosed, flatMetric_inner_self squareUniformization D,
    flatMetric_cover_inner squareUniformization D, hcomp, hvol, hl, hh,
    ho.1, ho.2.1, ho.2.2, hb, bounded_physical_memLp g (squareOneForm D) _ hb hvol⟩

/-- The projected quadratic form is harmonic for the actual Euclidean Kähler metric. -/
theorem quadratic_harmonic_model (D : DescentData squareUniformization) :
    QuadraticHarmonicContract D := by
  have hl : LocalPrimitiveOutput (quadraticForm D) :=
    localPrimitive_output squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
      quadraticMap quadraticMap_holomorphic
  have hc : DifferentialForm.exteriorDerivative (quadraticForm D) = 0 :=
    gamma_closed squareUniformization D (ContinuousLinearMap.id ℂ ℂ)
      quadraticMap quadraticMap_holomorphic
  have hh := harmonic_from_local_primitives (quadraticForm D) hc hl
  have ho := hh.2 (euclideanMetric (E := ℂ)) euclideanMetric_hermitian
    euclideanMetric_fundamental_closed
  exact ⟨euclideanMetric_hermitian, euclideanMetric_fundamental_closed, hl, hh, hc,
    ho.1, ho.2.1, ho.2.2⟩

end HolomorphicPullbackHarmonic.Models

end HarmonicMetricModelsProofInput

-- BEGIN HarmonicWholeProof
-- Input SHA256 a0f01811a233d31de93308c286c7320ea8ac27cd689b1a721ce25d5cf2aa3557
/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! Produce the entire reviewed family, including all actual models. -/
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section HarmonicWholeProofInput
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace HolomorphicPullbackHarmonic
namespace Models
open FCapacityNineConsumers
private local instance : AddCommGroup SquareTorus :=
  inferInstanceAs (AddCommGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : IsTopologicalAddGroup SquareTorus :=
  inferInstanceAs (IsTopologicalAddGroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
private local instance : CompactSpace SquareTorus := square_torus_topology.1
private local instance : T2Space SquareTorus := square_torus_topology.2.1
private local instance : ChartedSpace ℂ SquareTorus := squareTorusCharts
private local instance : IsManifold 𝓘(ℂ, ℂ) ∞ SquareTorus := squareTorus_isManifold
private local instance : IsManifold 𝓘(ℝ, ℂ) ∞ SquareTorus := ComplexManifold.realIsManifold
private local instance : InnerProductSpace ℝ PointModel :=
  InnerProductSpace.rclikeToReal ℂ PointModel

/-- All actual torus, nonlinear, inhabited rank-zero and Empty models are produced. -/
theorem genuine_models : GenuineModelsContract := by
  exact ⟨⟨descentData squareUniformization, identity_torus _, square_metric_model _,
    nonconstant_pullback _, quadratic_harmonic_model _, empty_original_manifold _⟩,
    ⟨descentData pointUniformization, inhabited_rank_zero _⟩⟩
end Models

universe uE uF uM uT
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {T : Type uT} [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The exact entire native statement family, with no descent or geometry contract premise. -/
theorem entire_statement_family (U : TorusUniformization (F := F) (T := T)) :
    EntireStatementFamily (E := E) (M := M) U :=
  ⟨complete_native_family U, Models.genuine_models⟩

omit [IsTopologicalAddGroup T] [CompactSpace T] in
/-- The literal independently reviewed original family follows with identical full hypotheses. -/
theorem entire_original_statement_family (U : TorusUniformization (F := F) (T := T)) :
    OriginalStatements.EntireStatementFamily (E := E) (M := M) U :=
  entire_statement_family U

end HolomorphicPullbackHarmonic

end HarmonicWholeProofInput

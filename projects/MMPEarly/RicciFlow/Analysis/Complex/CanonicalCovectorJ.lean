/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalKahlerRicciCompatibility
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Cotangent
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
import DifferentialGeometry.Geometry.Curvature.RicciSharpSmooth
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.CotangentCovariantDerivative
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Tensor0SRSCovariantDerivativeAgreement

/-! Canonical covector J on the original complex atlas and physical covectors.
The measurable quotient below is not silently identified with a core completion:
that identification, its Hilbert structure and its pointwise algebra are outputs.
No maximal Hodge domain or heat-evolution conclusion is asserted here.
-/
noncomputable section
open Bundle Manifold MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators

namespace DifferentialGeometry.ComplexDifferential.CanonicalCovectorJOriginal
universe uE uM
section Geometry
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
/-- The original complex atlas supplies its canonical real manifold structure. -/
local instance realManifoldInstance : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The actual continuous real cotangent fiber of the original manifold. -/
abbrev Covector (x : M) := TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ
/-- Raw sections are on the original carrier, before a.e. identification. -/
abbrev Section := ∀ x : M, Covector (E := E) x
/-- Topological support of a dependent covector section in the original topology. -/
def sectionSupport (a : Section (E := E) (M := M)) : Set M :=
  closure {x : M | a x ≠ 0}
omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
/-- The support predicate is literally the closure of the actual nonzero fiber locus. -/
theorem sectionSupport_def (a : Section (E := E) (M := M)) :
    sectionSupport a = closure {x : M | a x ≠ 0} := rfl
/-- The actual complex structure acts by precomposition, with no extra minus sign. -/
def jstar (a : Section (E := E) (M := M)) : Section (E := E) (M := M) :=
  fun x => (a x).comp (ComplexManifold.canonicalRealTangentJ x)
/-- Smoothness is in the native cotangent bundle topology. -/
def Smooth (a : Section (E := E) (M := M)) : Prop :=
  ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (a x))
/-- Original Hermitian compatibility and closed fundamental form. -/
def IsKahler (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  CanonicalKahler.Hermitian g ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0
/-- Physical cotangent metric, with the actual inverse Riemannian metric. -/
def pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : Covector (E := E) x) : ℝ := a (Geometry.Operator.metricSharp g x b.toLinearMap)
/-- Physical Ricci bilinear pairing; no boundedness or sign assumption is built in. -/
def ricciPair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : Covector (E := E) x) : ℝ := pair g x (a.comp (ricciSharp g x)) b
/-- Actual Levi-Civita derivative on the cotangent bundle. -/
def nabla (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : Section (E := E) (M := M)) (x : M) :=
  (cotangentCov (LeviCivita g)).toFun a x
/-- Physical Hilbert--Schmidt pairing, using a native pointwise orthonormal frame. -/
def dirichletPoint (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a b : Section (E := E) (M := M)) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    pair g x (nabla g a x (smoothOrthoFrame g x i x))
      (nabla g b x (smoothOrthoFrame g x i x))
/-- One-slot conversion of the existing native real one-form. -/
def formCovector (a : DifferentialForm 𝓘(ℝ, E) M 1) : Section (E := E) (M := M) :=
  fun x => (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ) (0 : Fin 1)).symm (a x)
/-- Evaluation of a native (0,1) tensor on the scalar unit and one tangent slot. -/
def tensorCovector (x : M) (T : TensorRSSpace 0 1 𝓘(ℝ, E) x) : Covector (E := E) x :=
  let e0 := (tensor0SSpaceFiberContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0 x).trans
    (continuousMultilinearCurryFin0 ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ).toContinuousLinearEquiv
  let e1 := (tensor0SSpaceFiberContinuousLinearEquiv (I := 𝓘(ℝ, E)) 1 x).trans
    (continuousMultilinearCurryFin1 ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ).toContinuousLinearEquiv
  e1 (T (e0.symm (1 : ℝ)))
/-- Physical section represented by an existing compact smooth tensor. -/
def coreSection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) : Section (E := E) (M := M) :=
  fun x => tensorCovector x (S.toSection x)

/-- Pointwise, smooth and sign identities are produced from the original geometry. -/
def FiberContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ a : Section (E := E) (M := M), jstar (jstar a) = -a) ∧
  (∀ (x : M) (a b : Covector (E := E) x),
    pair g x (a.comp (ComplexManifold.canonicalRealTangentJ x))
      (b.comp (ComplexManifold.canonicalRealTangentJ x)) = pair g x a b) ∧
  (∀ a : Section (E := E) (M := M), Smooth a → Smooth (jstar a)) ∧
  (∀ a : Section (E := E) (M := M), sectionSupport (jstar a) = sectionSupport a) ∧
  (∀ a : Section (E := E) (M := M), Smooth a → ∀ x v,
    nabla g (jstar a) x v = (nabla g a x v).comp (ComplexManifold.canonicalRealTangentJ x)) ∧
  (∀ a b : Section (E := E) (M := M), Smooth a → Smooth b → ∀ x,
    dirichletPoint g (jstar a) (jstar b) x = dirichletPoint g a b x) ∧
  (∀ (x : M) (a b : Covector (E := E) x),
    ricciPair g x (a.comp (ComplexManifold.canonicalRealTangentJ x))
      (b.comp (ComplexManifold.canonicalRealTangentJ x)) = ricciPair g x a b) ∧
  (∀ (x : M) (a : Covector (E := E) x),
    (a.comp (ComplexManifold.canonicalRealTangentJ x)).comp (ricciSharp g x) =
      (a.comp (ricciSharp g x)).comp (ComplexManifold.canonicalRealTangentJ x)) ∧
  ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
    formCovector (ComplexManifold.canonicalDC f) =
      (- (1 / 2) : ℝ) • jstar
        (formCovector (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f)))

variable [SigmaCompactSpace M]
/-- The physical volume uses the Borel structure of the original topology. -/
local instance canonicalMeasurableSpace : MeasurableSpace M := borel M
/-- The selected measurable structure is definitionally the original Borel structure. -/
local instance canonicalBorelSpace : BorelSpace M := ⟨rfl⟩
/-- The original physical Riemannian volume with its canonical source Borel structure. -/
def volume (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Measure M :=
  riemannianVolumeMeasure 𝓘(ℝ, E) M g
/-- An actual measurable covector with finite physical mass; no frame is supplied. -/
structure RawL2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) where
  /-- The actual measurable covector representative. -/
  «section» : Section (E := E) (M := M)
  /-- Measurability in the original cotangent total-space Borel structure. -/
  measurable :
    letI : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
    AEMeasurable (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x («section» x)) (volume g)
  /-- Finite physical square mass for the actual Riemannian volume. -/
  finite_mass : Integrable (fun x => pair g x («section» x) («section» x)) (volume g)
/-- Physical equality is equality of actual fibers almost everywhere for this volume. -/
def rawSetoid (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Setoid (RawL2 g) where
  r a b := ∀ᵐ x ∂volume g, a.section x = b.section x
  iseqv := ⟨fun _ => Filter.Eventually.of_forall (fun _ => rfl),
    fun h => h.mono (fun _ hx => hx.symm), fun h k => h.and k |>.mono (fun _ hx => hx.1.trans hx.2)⟩
/-- The actual a.e. quotient, not a renamed abstract completion. -/
def PhysicalL2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) := Quotient (rawSetoid g)
/-- Canonical quotient map of a physical representative. -/
def rawClass (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : RawL2 g) : PhysicalL2 g :=
  Quotient.mk (rawSetoid g) a
/-- Native connection energy on the existing minimal H¹ completion. -/
def energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : TensorH1Compl g 0 1) : ℝ :=
  ‖tensorCovGradL2Compl g 0 1 a‖ ^ 2

/-- Required core map and physical interpretation; nothing here is a caller premise. -/
def CoreLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (C : SmoothCcTensor g 0 1 →ₗ[ℝ] SmoothCcTensor g 0 1) : Prop :=
  (∀ S, coreSection g (C S) = jstar (coreSection g S)) ∧
  (∀ S, C (C S) = -S) ∧
  (∀ S, tsupport (C S).toFun = tsupport S.toFun) ∧
  (∀ S, Smooth (coreSection g S)) ∧
  (∀ a : Section (E := E) (M := M), Smooth a → IsCompact (sectionSupport a) →
    ∃ S : SmoothCcTensor g 0 1, coreSection g S = a) ∧
  (∀ S T, Integrable (fun x => pair g x (coreSection g S x) (coreSection g T x)) (volume g)) ∧
  (∀ S T, Integrable (dirichletPoint g (coreSection g S) (coreSection g T)) (volume g)) ∧
  (∀ S T : SmoothCcTensor g 0 1, ⟪(S : TensorL2 0 1 g), (T : TensorL2 0 1 g)⟫_ℝ =
    ∫ x, pair g x (coreSection g S x) (coreSection g T x) ∂volume g) ∧
  (∀ S T, tensorCovDerivPointwiseInner g 0 1 S T =
    dirichletPoint g (coreSection g S) (coreSection g T)) ∧
  ∀ S, energy g (smoothToTensorH1Compl g 0 1 ⟨S⟩) =
    ∫ x, dirichletPoint g (coreSection g S) (coreSection g S) x ∂volume g

/-- Both existing native completions, their actual minimal-domain graph and whole core sequences. -/
def CompletionLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (C : SmoothCcTensor g 0 1 →ₗ[ℝ] SmoothCcTensor g 0 1)
    (J0 : TensorL2 0 1 g ≃ₗᵢ[ℝ] TensorL2 0 1 g)
    (J1 : TensorH1Compl g 0 1 ≃ₗᵢ[ℝ] TensorH1Compl g 0 1) : Prop :=
  (∀ S : SmoothCcTensor g 0 1, J0 (S : TensorL2 0 1 g) = (C S : TensorL2 0 1 g)) ∧
  (∀ S, J1 (smoothToTensorH1Compl g 0 1 ⟨S⟩) = smoothToTensorH1Compl g 0 1 ⟨C S⟩) ∧
  (∀ a, J0 (J0 a) = -a) ∧ (∀ a, J1 (J1 a) = -a) ∧
  (∀ a, J0.symm a = -J0 a) ∧ (∀ a, J1.symm a = -J1 a) ∧
  (∀ a, TensorH1ComplToTensorL2 g 0 1 (J1 a) = J0 (TensorH1ComplToTensorL2 g 0 1 a)) ∧
  (∀ a, ‖a‖ ^ 2 = ‖TensorH1ComplToTensorL2 g 0 1 a‖ ^ 2 + energy g a) ∧
  (∀ a, energy g (J1 a) = energy g a) ∧
  (∀ a b, ⟪tensorCovGradL2Compl g 0 1 (J1 a), tensorCovGradL2Compl g 0 1 (J1 b)⟫_ℝ =
    ⟪tensorCovGradL2Compl g 0 1 a, tensorCovGradL2Compl g 0 1 b⟫_ℝ) ∧
  Function.Injective (TensorH1ComplToTensorL2 g 0 1) ∧
  DenseRange (TensorH1ComplToTensorL2 g 0 1) ∧
  DenseRange (fun S : SmoothCcTensor g 0 1 => smoothToTensorH1Compl g 0 1 ⟨S⟩) ∧
  IsClosed {p : TensorL2 0 1 g × TensorL2 0 2 g | ∃ a : TensorH1Compl g 0 1,
    TensorH1ComplToTensorL2 g 0 1 a = p.1 ∧ tensorCovGradL2Compl g 0 1 a = p.2} ∧
  (∀ a, ∃ S : ℕ → SmoothCcTensor g 0 1,
    Tendsto (fun n => smoothToTensorH1Compl g 0 1 ⟨S n⟩) atTop (𝓝 a)) ∧
  (∀ (S : ℕ → SmoothCcTensor g 0 1) a,
    Tendsto (fun n => smoothToTensorH1Compl g 0 1 ⟨S n⟩) atTop (𝓝 a) →
    Tendsto (fun n => smoothToTensorH1Compl g 0 1 ⟨C (S n)⟩) atTop (𝓝 (J1 a))) ∧
  (∀ K0 : TensorL2 0 1 g →L[ℝ] TensorL2 0 1 g,
    (∀ S : SmoothCcTensor g 0 1, K0 (S : TensorL2 0 1 g) = (C S : TensorL2 0 1 g)) →
    K0 = J0.toContinuousLinearEquiv.toContinuousLinearMap) ∧
  ∀ K1 : TensorH1Compl g 0 1 →L[ℝ] TensorH1Compl g 0 1,
    (∀ S : SmoothCcTensor g 0 1, K1 (smoothToTensorH1Compl g 0 1 ⟨S⟩) =
      smoothToTensorH1Compl g 0 1 ⟨C S⟩) → K1 = J1.toContinuousLinearEquiv.toContinuousLinearMap

/-- Produce the physical quotient Hilbert structure and its canonical native realization.
Pointwise algebra and the physical integral prescribe the produced structure.
No global measurable frame, desired density, or desired representation is assumed. -/
def PhysicalQuotientLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (J0 : TensorL2 0 1 g ≃ₗᵢ[ℝ] TensorL2 0 1 g) : Prop :=
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qS : NormedSpace ℝ (PhysicalL2 g),
  letI := qS
  ∃ qI : InnerProductSpace ℝ (PhysicalL2 g),
  letI := qI
  ∃ R : TensorL2 0 1 g ≃ₗᵢ[ℝ] PhysicalL2 g,
  ∃ Jq : PhysicalL2 g ≃ₗᵢ[ℝ] PhysicalL2 g,
    CompleteSpace (PhysicalL2 g) ∧
    (∀ a b : RawL2 g, Integrable (fun x => pair g x (a.section x) (b.section x)) (volume g)) ∧
    (∀ a b : RawL2 g, ⟪rawClass g a, rawClass g b⟫_ℝ =
      ∫ x, pair g x (a.section x) (b.section x) ∂volume g) ∧
    (∀ a b : RawL2 g, ∃ c : RawL2 g,
      c.section = a.section + b.section ∧ rawClass g c = rawClass g a + rawClass g b) ∧
    (∀ (t : ℝ) (a : RawL2 g), ∃ b : RawL2 g,
      b.section = t • a.section ∧ rawClass g b = t • rawClass g a) ∧
    (∃ a : RawL2 g, a.section = 0 ∧ rawClass g a = 0) ∧
    (∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
      a.section = coreSection g S ∧ R (S : TensorL2 0 1 g) = rawClass g a) ∧
    (∀ a : RawL2 g, ∃ b : RawL2 g,
      b.section = jstar a.section ∧ Jq (rawClass g a) = rawClass g b) ∧
    (∀ v, R (J0 v) = Jq (R v)) ∧ (∀ q, Jq (Jq q) = -q) ∧
    (∀ q, Jq.symm q = -Jq q) ∧
    (∀ q, q ∈ range (fun a => R (TensorH1ComplToTensorL2 g 0 1 a)) ↔
      Jq q ∈ range (fun a => R (TensorH1ComplToTensorL2 g 0 1 a))) ∧
    (∀ a : RawL2 g, ∃ S : ℕ → SmoothCcTensor g 0 1,
      Tendsto (fun n => R (S n : TensorL2 0 1 g)) atTop (𝓝 (rawClass g a))) ∧
    ∀ R' : TensorL2 0 1 g ≃ₗᵢ[ℝ] PhysicalL2 g,
      (∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
        a.section = coreSection g S ∧ R' (S : TensorL2 0 1 g) = rawClass g a) → R' = R

/-- Ricci integrability is retained exactly; compact smooth inputs supply it.
The equality on arbitrary integrable pairs is a.e.-representative independent. -/
def RicciIntegralContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ a b : Section (E := E) (M := M),
    Integrable (fun x => ricciPair g x (jstar a x) (jstar b x)) (volume g) ↔
      Integrable (fun x => ricciPair g x (a x) (b x)) (volume g)) ∧
  (∀ a b : Section (E := E) (M := M),
    Integrable (fun x => ricciPair g x (a x) (b x)) (volume g) →
    (∫ x, ricciPair g x (jstar a x) (jstar b x) ∂volume g) =
      ∫ x, ricciPair g x (a x) (b x) ∂volume g) ∧
  (∀ S T : SmoothCcTensor g 0 1,
    Integrable (fun x => ricciPair g x (coreSection g S x) (coreSection g T x)) (volume g)) ∧
  ∀ a b a' b' : RawL2 g,
    (∀ᵐ x ∂volume g, a.section x = a'.section x) →
    (∀ᵐ x ∂volume g, b.section x = b'.section x) →
    Integrable (fun x => ricciPair g x (a.section x) (b.section x)) (volume g) →
    Integrable (fun x => ricciPair g x (a'.section x) (b'.section x)) (volume g) ∧
    (∫ x, ricciPair g x (a.section x) (b.section x) ∂volume g) =
      ∫ x, ricciPair g x (a'.section x) (b'.section x) ∂volume g

/-- The whole coherent completion and quotient family shares the same actual J0 and core. -/
def NativeContract : Prop :=
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, IsKahler g →
    FiberContract g ∧ RicciIntegralContract g ∧
    ∃ C : SmoothCcTensor g 0 1 →ₗ[ℝ] SmoothCcTensor g 0 1,
    ∃ J0 : TensorL2 0 1 g ≃ₗᵢ[ℝ] TensorL2 0 1 g,
    ∃ J1 : TensorH1Compl g 0 1 ≃ₗᵢ[ℝ] TensorH1Compl g 0 1,
      CoreLaws g C ∧ CompletionLaws g C J0 J1 ∧ PhysicalQuotientLaws g J0
end Geometry

/-- Pointwise geometry does not need sigma-compactness or a measure. -/
def FiberFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M],
  letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, IsKahler g → FiberContract g

/-- Every original complex-manifold context is explicit, including the degenerate cases. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M],
    NativeContract (E := E) (M := M)
end DifferentialGeometry.ComplexDifferential.CanonicalCovectorJOriginal

namespace DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ
open CanonicalCovectorJOriginal
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The real smooth atlas is the one induced by the original complex atlas. -/
local instance realManifoldInstance : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Precomposition by canonical J squares to minus the original covector section. -/
theorem jstar_jstar (a : Section (E := E) (M := M)) : jstar (jstar a) = -a := by
  funext x
  ext v
  change a x (ComplexManifold.canonicalRealTangentJ x
    (ComplexManifold.canonicalRealTangentJ x v)) = -(a x v)
  rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg]

/-- Canonical J preserves the zero locus of an actual covector section. -/
theorem jstar_eq_zero_iff (a : Section (E := E) (M := M)) (x : M) :
    jstar a x = 0 ↔ a x = 0 := by
  constructor
  · intro h
    have hsq := congrFun (jstar_jstar a) x
    have hz : jstar (jstar a) x = 0 := by
      change (jstar a x).comp (ComplexManifold.canonicalRealTangentJ x) = 0
      rw [h, ContinuousLinearMap.zero_comp]
    rw [hz] at hsq
    exact neg_eq_zero.mp hsq.symm
  · intro h
    change (a x).comp (ComplexManifold.canonicalRealTangentJ x) = 0
    rw [h, ContinuousLinearMap.zero_comp]

/-- The support is preserved in the original topology, without a compactness assumption. -/
theorem sectionSupport_jstar (a : Section (E := E) (M := M)) :
    sectionSupport (jstar a) = sectionSupport a := by
  unfold sectionSupport
  congr 1
  ext x
  exact not_congr (jstar_eq_zero_iff a x)

/-- Precomposition by canonical J is a real linear action on raw covector sections. -/
def jstarLinear : Section (E := E) (M := M) →ₗ[ℝ] Section (E := E) (M := M) where
  toFun := jstar
  map_add' a b := by
    funext x
    ext v
    rfl
  map_smul' t a := by
    funext x
    ext v
    rfl

/-- The inverse fiber action is minus J, with no choice of a local frame. -/
def jstarLinearEquiv : Section (E := E) (M := M) ≃ₗ[ℝ] Section (E := E) (M := M) :=
  { jstarLinear with
    invFun := fun a => -jstar a
    left_inv := fun a => by
      change -jstar (jstar a) = a
      rw [jstar_jstar, neg_neg]
    right_inv := fun a => by
      change jstarLinear (-jstar a) = a
      rw [map_neg]
      change -jstar (jstar a) = a
      rw [jstar_jstar, neg_neg] }

/-- Raising an index sends precomposition by J to minus J on the raised vector. -/
theorem metricSharp_jstar [FiniteDimensional ℂ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalKahler.Hermitian g)
    (x : M) (a : Covector (E := E) x) :
    Geometry.Operator.metricSharp g x
      (a.comp (ComplexManifold.canonicalRealTangentJ x)).toLinearMap =
        -ComplexManifold.canonicalRealTangentJ x
          (Geometry.Operator.metricSharp g x a.toLinearMap) := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro v
  rw [Geometry.Operator.inner_metricSharp]
  have h := hg x (Geometry.Operator.metricSharp g x a.toLinearMap)
    (ComplexManifold.canonicalRealTangentJ x v)
  rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg] at h
  change -g.inner x (ComplexManifold.canonicalRealTangentJ x
    (Geometry.Operator.metricSharp g x a.toLinearMap)) v = _ at h
  rw [Geometry.Operator.inner_metricSharp] at h
  change a (ComplexManifold.canonicalRealTangentJ x v) = _
  rw [map_neg, neg_apply]
  exact h.symm

/-- The actual inverse-metric covector pairing is invariant under canonical J. -/
theorem pair_jstar [FiniteDimensional ℂ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalKahler.Hermitian g)
    (x : M) (a b : Covector (E := E) x) :
    pair g x (a.comp (ComplexManifold.canonicalRealTangentJ x))
      (b.comp (ComplexManifold.canonicalRealTangentJ x)) = pair g x a b := by
  unfold pair
  rw [metricSharp_jstar g hg]
  change a (ComplexManifold.canonicalRealTangentJ x
    (-ComplexManifold.canonicalRealTangentJ x
      (Geometry.Operator.metricSharp g x b.toLinearMap))) = _
  rw [map_neg, ComplexManifold.canonicalRealTangentJ_sq, neg_neg]

/-- Canonical J commutes with raised Ricci on the actual cotangent fiber. -/
theorem ricciSharp_jstar [FiniteDimensional ℂ E] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (x : M) (a : Covector (E := E) x) :
    (a.comp (ComplexManifold.canonicalRealTangentJ x)).comp (ricciSharp g x) =
      (a.comp (ricciSharp g x)).comp (ComplexManifold.canonicalRealTangentJ x) := by
  ext v
  exact congrArg a (congrArg (fun f => f v)
    (CanonicalKahlerRicciCompatibility.ricciSharp_canonicalJ g hg.1 hg.2 x)).symm

/-- Ricci pairing is invariant without imposing a global Ricci bound. -/
theorem ricciPair_jstar [FiniteDimensional ℂ E] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (x : M) (a b : Covector (E := E) x) :
    ricciPair g x (a.comp (ComplexManifold.canonicalRealTangentJ x))
      (b.comp (ComplexManifold.canonicalRealTangentJ x)) = ricciPair g x a b := by
  unfold ricciPair
  rw [ricciSharp_jstar g hg, pair_jstar g hg.1]

/-- Smoothness is preserved in the native cotangent bundle topology. -/
theorem smooth_jstar (a : Section (E := E) (M := M)) (ha : Smooth a) :
    Smooth (jstar a) := by
  exact ha.clm_bundle_comp
    (ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun

/-- The Levi-Civita covector derivative commutes with the actual canonical J action. -/
theorem nabla_jstar [FiniteDimensional ℂ E] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (a : Section (E := E) (M := M)) (ha : Smooth a) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    nabla g (jstar a) x v = (nabla g a x v).comp (ComplexManifold.canonicalRealTangentJ x) := by
  ext w
  let Y : ∀ y : M, TangentSpace 𝓘(ℝ, E) y := smoothExtensionTangent x w
  have hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y) :=
    smoothExtensionTangent_contMDiff x w
  have hYx : Y x = w := smoothExtensionTangent_eq x w
  have hJY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (T% (fun y => ComplexManifold.canonicalRealTangentJ y (Y y))) :=
    fun y => CanonicalKahler.canonicalJ_apply_contMDiffAt Y y (hY y)
  have h1 := cotangentCov_dualPairing (LeviCivita g)
    ((smooth_jstar a ha x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp)) v
  have h2 := cotangentCov_dualPairing (LeviCivita g)
    ((ha x).mdifferentiableAt (by simp))
    ((hJY x).mdifferentiableAt (by simp)) v
  have hp := CanonicalKahler.localParallel_of_closed g hg.1 hg.2 Y x (hY x) v
  rw [hp] at h2
  change mvfderiv 𝓘(ℝ, E) (fun y => a y (ComplexManifold.canonicalRealTangentJ y (Y y))) x v =
    (nabla g (jstar a) x v) (Y x) +
      a x (ComplexManifold.canonicalRealTangentJ x (LeviCivita g Y x v)) at h1
  change mvfderiv 𝓘(ℝ, E) (fun y => a y (ComplexManifold.canonicalRealTangentJ y (Y y))) x v =
    (nabla g a x v) (ComplexManifold.canonicalRealTangentJ x (Y x)) +
      a x (ComplexManifold.canonicalRealTangentJ x (LeviCivita g Y x v)) at h2
  rw [hYx] at h1 h2
  exact add_right_cancel (h1.symm.trans h2)

/-- The physical Hilbert--Schmidt connection pairing is preserved. -/
theorem dirichletPoint_jstar [FiniteDimensional ℂ E] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (a b : Section (E := E) (M := M)) (ha : Smooth a) (hb : Smooth b) (x : M) :
    dirichletPoint g (jstar a) (jstar b) x = dirichletPoint g a b x := by
  unfold dirichletPoint
  apply Finset.sum_congr rfl
  intro i _
  rw [nabla_jstar g hg a ha, nabla_jstar g hg b hb, pair_jstar g hg.1]

/-- One-form conversion evaluates on the actual single tangent slot. -/
theorem formCovector_apply (a : DifferentialForm 𝓘(ℝ, E) M 1)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    formCovector a x v = a x (fun _ : Fin 1 => v) := rfl

/-- The canonical normalization is exactly minus one half of precomposition by J. -/
theorem canonicalDC_eq_jstar (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    formCovector (ComplexManifold.canonicalDC f) =
      (- (1 / 2) : ℝ) • jstar
        (formCovector (DifferentialForm.exteriorDerivative
          (DifferentialForm.ofFunctionMap f))) := by
  funext x
  ext v
  rw [formCovector_apply]
  have hv : (fun _ : Fin 1 => v) = ![v] := by ext i; fin_cases i; rfl
  rw [hv, ComplexManifold.canonicalDC_apply]
  change -(mvfderiv 𝓘(ℝ, E) f x (ComplexManifold.canonicalRealTangentJ x v)) / 2 =
    (- (1 / 2) : ℝ) * formCovector
      (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f)) x
        (ComplexManifold.canonicalRealTangentJ x v)
  rw [formCovector_apply]
  have hd := DifferentialForm.exteriorDerivative_ofFunction_apply f f.contMDiff x
    (ComplexManifold.canonicalRealTangentJ x v)
  change (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f) x)
    (fun _ : Fin 1 => ComplexManifold.canonicalRealTangentJ x v) = _ at hd
  rw [hd]
  ring

/-- All pointwise, smooth, covariant, Ricci and normalized dC identities share canonical J. -/
theorem fiberContract [FiniteDimensional ℂ E] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) : FiberContract g := by
  exact ⟨jstar_jstar, pair_jstar g hg.1, smooth_jstar, sectionSupport_jstar,
    nabla_jstar g hg, dirichletPoint_jstar g hg, ricciPair_jstar g hg,
    ricciSharp_jstar g hg, canonicalDC_eq_jstar⟩

/-- The whole original pointwise family includes all dimensions and the empty manifold. -/
theorem fiberFamily : FiberFamily.{uE, uM} := by
  intro E _ _ _ M _ _ _ _ g hg
  exact fiberContract g hg

section Core
variable [FiniteDimensional ℂ E] [T2Space M]

/-- A covector becomes an actual rank-(0,1) tensor by scalar multiplication. -/
def covectorTensor (x : M) (a : Covector (E := E) x) : TensorRSSpace 0 1 𝓘(ℝ, E) x :=
  Tensor0SSpace.toRS0
    ((tensor0SSpaceFiberContinuousLinearEquiv (I := 𝓘(ℝ, E)) 1 x).symm
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ).symm a))

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Evaluation of the genuine fiber tensor uses its scalar input and tangent slot. -/
theorem covectorTensor_apply (x : M) (a : Covector (E := E) x)
    (c : Tensor0SSpace 0 𝓘(ℝ, E) x) (v : Fin 1 → TangentSpace 𝓘(ℝ, E) x) :
    covectorTensor x a c v = c Fin.elim0 * a (v 0) := rfl

omit [T2Space M] in
/-- The approved evaluation of a rank-(0,1) tensor has its literal physical value. -/
theorem tensorCovector_apply (x : M) (T : TensorRSSpace 0 1 𝓘(ℝ, E) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    tensorCovector x T v =
      T (Tensor0SField.one0 (I := 𝓘(ℝ, E)) (M := M) ∞ x) (fun _ => v) := rfl

omit [T2Space M] in
/-- Conversion back from the actual tensor returns the original covector. -/
theorem tensorCovector_covectorTensor (x : M) (a : Covector (E := E) x) :
    tensorCovector x (covectorTensor x a) = a := by
  ext v
  rw [tensorCovector_apply, covectorTensor_apply]
  change (1 : ℝ) * a v = a v
  exact one_mul _

omit [T2Space M] in
/-- Every actual rank-(0,1) fiber tensor is recovered from its evaluation. -/
theorem covectorTensor_tensorCovector (x : M) (T : TensorRSSpace 0 1 𝓘(ℝ, E) x) :
    covectorTensor x (tensorCovector x T) = T := by
  ext c v
  rw [covectorTensor_apply, tensorCovector_apply]
  have hc : c = c Fin.elim0 • Tensor0SField.one0 (I := 𝓘(ℝ, E)) (M := M) ∞ x := by
    ext w
    rw [smul_apply, smul_eq_mul]
    change c w = c Fin.elim0 * (1 : ℝ)
    rw [mul_one]
    exact congrArg c (Subsingleton.elim _ _)
  calc
    c Fin.elim0 * T (Tensor0SField.one0 (I := 𝓘(ℝ, E)) (M := M) ∞ x)
        (fun _ => v 0) =
        T (c Fin.elim0 • Tensor0SField.one0 (I := 𝓘(ℝ, E)) (M := M) ∞ x) v := by
      rw [map_smul, smul_apply, smul_eq_mul]
      congr 2
      ext i
      fin_cases i
      rfl
    _ = T c v := congrArg (fun d => T d v) hc.symm

/-- The native smooth rank-(0,1) field is constructed from the covector itself. -/
def covectorTensorField (a : Section (E := E) (M := M)) (ha : Smooth a) :
    TensorRSField (𝕜 := ℝ) (I := 𝓘(ℝ, E)) (M := M) ∞ 0 1 := by
  letI : @FiberBundle M E _ _ (TangentSpace 𝓘(ℝ, E)) _
      (fun x => (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M x).toUniformSpace.toTopologicalSpace) :=
    TangentSpace.fiberBundle (I := 𝓘(ℝ, E))
  letI : @VectorBundle ℝ M E (TangentSpace 𝓘(ℝ, E)) _
      (fun x => (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M x).toAddCommMonoid)
      (fun x => (normedSpaceTangentSpace 𝓘(ℝ, E) M x).toModule) _ _ _ _
      (fun x => (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M x).toUniformSpace.toTopologicalSpace)
      inferInstance := TangentSpace.vectorBundle (I := 𝓘(ℝ, E))
  let α : Tensor0SField (𝕜 := ℝ) (I := 𝓘(ℝ, E)) (M := M) ∞ 1 :=
    ⟨fun x => (DifferentialForm.ofCotangent a ha x).toContinuousMultilinearMap,
      ContMDiff.alternating_bundle_toMultilinear
        (𝕜 := ℝ) (E := E) (H := E) (M := M)
        (EP := E) (HP := E) (P := M)
        (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (F := E)
        (V := TangentSpace 𝓘(ℝ, E)) (b := id)
        (DifferentialForm.ofCotangent a ha).contMDiff⟩
  exact α.toTensorRSField ∞

omit [T2Space M] in
/-- The constructed smooth tensor has the prescribed actual fiber at each point. -/
theorem covectorTensorField_apply (a : Section (E := E) (M := M)) (ha : Smooth a)
    (x : M) : covectorTensorField a ha x = covectorTensor x (a x) := by
  ext c v
  rfl

/-- Every native smooth rank-(0,1) tensor evaluates to a smooth covector section. -/
theorem smooth_tensorCovector (T : TensorRSField (𝕜 := ℝ) (I := 𝓘(ℝ, E)) (M := M) ∞ 0 1) :
    Smooth (fun x => tensorCovector x (T x)) := by
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Y x
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have h := TensorMultilinear.contMDiff_tensor0SField_apply
    (TensorRSField.rs0 T) (fun _ : Fin 1 => Y)
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply, tensorCovector_apply, TensorRSField.rs0_apply] using h x

/-- Compact smooth native tensors have their actual smooth covector interpretation. -/
theorem smooth_coreSection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) : Smooth (coreSection g S) :=
  smooth_tensorCovector S.toSection

omit [T2Space M] in
/-- The native fiber conversion vanishes exactly when its actual covector vanishes. -/
theorem covectorTensor_eq_zero_iff (x : M) (a : Covector (E := E) x) :
    covectorTensor x a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have he := tensorCovector_covectorTensor x a
    rw [h] at he
    exact he.symm
  · rintro rfl
    ext c v
    rw [covectorTensor_apply]
    exact mul_zero _

omit [T2Space M] in
/-- Compact support is transported exactly, using the original topology. -/
theorem tensorCovector_support (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) : sectionSupport (coreSection g S) = tsupport S.toFun := by
  unfold sectionSupport tsupport
  congr 1
  ext x
  apply not_congr
  constructor
  · intro h
    have hi := covectorTensor_tensorCovector x (S.toSection x)
    change covectorTensor x (coreSection g S x) = S.toSection x at hi
    rw [h, (covectorTensor_eq_zero_iff x 0).mpr rfl] at hi
    change TensorRSSpace.toModel (S.toSection x) = 0
    rw [← hi, TensorRSSpace.toModel_zero]
  · intro h
    have hz : S.toSection x = 0 := by
      apply (tensorRSSpaceContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0 1 x).injective
      change S.toFun x = TensorRSSpace.toModel 0
      rw [h, TensorRSSpace.toModel_zero]
    change tensorCovector x (S.toSection x) = 0
    rw [hz]
    rfl

/-- Every compact smooth actual covector has a native compact tensor representative. -/
def compactCovectorTensor (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : Section (E := E) (M := M)) (ha : Smooth a) (hc : IsCompact (sectionSupport a)) :
    SmoothCcTensor g 0 1 where
  toSection := covectorTensorField a ha
  hasCompactSupport := by
    apply HasCompactSupport.intro hc
    intro x hx
    have hz : a x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    change TensorRSSpace.toModel (covectorTensorField a ha x) = 0
    rw [covectorTensorField_apply, hz, (covectorTensor_eq_zero_iff x 0).mpr rfl,
      TensorRSSpace.toModel_zero]

/-- The representative agrees with the original section at every point. -/
theorem coreSection_compactCovectorTensor (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : Section (E := E) (M := M)) (ha : Smooth a) (hc : IsCompact (sectionSupport a)) :
    coreSection g (compactCovectorTensor g a ha hc) = a := by
  funext x
  change tensorCovector x (covectorTensorField a ha x) = a x
  rw [covectorTensorField_apply, tensorCovector_covectorTensor]

omit [T2Space M] in
/-- Physical evaluation is faithful on the whole native compact tensor core. -/
theorem coreSection_injective (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Function.Injective (coreSection g) := by
  intro S T h
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hx := congrArg (covectorTensor x) (congrFun h x)
  simpa only [coreSection, covectorTensor_tensorCovector] using hx

omit [T2Space M] in
/-- Addition on the compact core is pointwise addition of its actual covectors. -/
theorem coreSection_add (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S T : SmoothCcTensor g 0 1) : coreSection g (S + T) = coreSection g S + coreSection g T := by
  funext x
  ext v
  rfl

omit [T2Space M] in
/-- Scalar multiplication on the compact core has its actual pointwise meaning. -/
theorem coreSection_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (t : ℝ) (S : SmoothCcTensor g 0 1) : coreSection g (t • S) = t • coreSection g S := by
  funext x
  ext v
  rfl

/-- The actual canonical J action on the existing compact smooth tensor core. -/
def coreJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    SmoothCcTensor g 0 1 →ₗ[ℝ] SmoothCcTensor g 0 1 where
  toFun S := compactCovectorTensor g (jstar (coreSection g S))
    (smooth_jstar _ (smooth_coreSection g S))
    (by rw [sectionSupport_jstar, tensorCovector_support]; exact S.hasCompactSupport)
  map_add' S T := by
    apply coreSection_injective g
    simp only [coreSection_compactCovectorTensor, coreSection_add]
    exact jstarLinear.map_add _ _
  map_smul' t S := by
    apply coreSection_injective g
    simp only [coreSection_compactCovectorTensor, coreSection_smul, RingHom.id_apply]
    exact jstarLinear.map_smul t _

/-- The core action is exactly J on the original covector section. -/
theorem coreSection_coreJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) : coreSection g (coreJ g S) = jstar (coreSection g S) := by
  dsimp only [coreJ, LinearMap.coe_mk, AddHom.coe_mk]
  exact coreSection_compactCovectorTensor g _ _ _

/-- The compact core action squares to minus the identity. -/
theorem coreJ_coreJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : SmoothCcTensor g 0 1) :
    coreJ g (coreJ g S) = -S := by
  apply coreSection_injective g
  rw [coreSection_coreJ, coreSection_coreJ, jstar_jstar]
  funext x
  ext v
  rfl

/-- Canonical J preserves exact native compact support. -/
theorem coreJ_support (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : SmoothCcTensor g 0 1) :
    tsupport (coreJ g S).toFun = tsupport S.toFun := by
  rw [← tensorCovector_support, coreSection_coreJ, sectionSupport_jstar,
    tensorCovector_support]

omit [T2Space M] in
/-- The Riemannian sharp in the native tensor fiber is the physical metric sharp. -/
theorem cotangentSharp_eq_metricSharp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (a : Tensor0SSpace 1 𝓘(ℝ, E) x) :
    cotangentSharp g x a = Geometry.Operator.metricSharp g x (cotangentToDual a) := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro v
  rw [cotangentSharp_inner, Geometry.Operator.inner_metricSharp]

omit [T2Space M] in
/-- The native rank-(0,1) tensor inner product is exactly the physical covector metric. -/
theorem tensorInner_eq_pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (S T : TensorRSSpace 0 1 𝓘(ℝ, E) x) :
    tensorInnerPointwise g 0 1 x (TensorRSSpace.toModel S) (TensorRSSpace.toModel T) =
      pair g x (tensorCovector x S) (tensorCovector x T) := by
  rw [tensorInnerPointwise_eq_inner0S, inner0S_one_eq_cotangent, cotangentInner_eq_sharp,
    cotangentSharp_eq_metricSharp, cotangentSharp_eq_metricSharp,
    Geometry.Operator.inner_metricSharp]
  rfl

/-- The native covariant tensor derivative evaluates to the physical cotangent derivative. -/
theorem tensorCovector_covDeriv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    tensorCovector x (tensorCovDerivAt g 0 1 S x
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x v)) =
      nabla g (coreSection g S) x v := by
  ext w
  have hθ : MDiffAtCotangent (ccTensorOneForm g S) x :=
    ((smooth_coreSection g S) x).mdifferentiableAt (by simp)
  have hUz : TensorSectionMDiffAt (I := 𝓘(ℝ, E)) 1
      (unitEvalSection g 1 S) x :=
    ((contMDiff_unitEvalSection g 1 S) x).mdifferentiableAt (by simp)
  exact (cotangentCov_eq_tensorCovDerivAt_ccTensor01 g S hθ hUz v w).symm

/-- The native Dirichlet integrand is the physical Hilbert--Schmidt covector pairing. -/
theorem tensorCovDerivInner_eq_dirichletPoint (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S T : SmoothCcTensor g 0 1) (x : M) :
    tensorCovDerivPointwiseInner g 0 1 S T x =
      dirichletPoint g (coreSection g S) (coreSection g T) x := by
  classical
  let frame := (smoothOrthoFrameBasis g x).map
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).toLinearEquiv
  have hf (i : Fin (Module.finrank ℝ E)) : frame i =
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x
        (smoothOrthoFrame g x i x) := by
    rw [Module.Basis.map_apply, smoothOrthoFrameBasis_apply]
    rfl
  have ho : ∀ i j, modelInnerAt g x (frame i) (frame j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    rw [hf i, hf j, modelInnerAt_apply,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum g 0 1 S T x frame ho]
  unfold dirichletPoint
  apply Finset.sum_congr rfl
  intro i _
  rw [hf i, tensorInner_eq_pair, tensorCovector_covDeriv, tensorCovector_covDeriv]

variable [SigmaCompactSpace M]
/-- The proof uses the Borel structure of the unchanged original topology. -/
local instance canonicalMeasurableSpace : MeasurableSpace M := borel M
/-- The proof Borel instance is definitionally the original Borel structure. -/
local instance canonicalBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The physical pairing of compact smooth core covectors is integrable. -/
theorem integrable_core_pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S T : SmoothCcTensor g 0 1) :
    Integrable (fun x => pair g x (coreSection g S x) (coreSection g T x)) (volume g) := by
  have h := SmoothCcTensor.integrable_inner_cross S T
  exact h.congr (Filter.Eventually.of_forall fun x =>
    tensorInner_eq_pair g x (S.toSection x) (T.toSection x))

/-- Native completion inner products of compact cores equal their physical integral. -/
theorem core_inner_eq_integral (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S T : SmoothCcTensor g 0 1) :
    ⟪(S : TensorL2 0 1 g), (T : TensorL2 0 1 g)⟫_ℝ =
      ∫ x, pair g x (coreSection g S x) (coreSection g T x) ∂volume g := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => tensorInner_eq_pair g x _ _

/-- The physical connection pairing of compact core covectors is integrable. -/
theorem integrable_core_dirichlet (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S T : SmoothCcTensor g 0 1) :
    Integrable (dirichletPoint g (coreSection g S) (coreSection g T)) (volume g) := by
  have h := SmoothCcTensor.integrable_inner_cross (covGrad g 0 1 S) (covGrad g 0 1 T)
  apply h.congr
  filter_upwards [] with x
  change tensorInnerPointwise g 0 2 x
    (TensorRSSpace.toModel ((covGrad g 0 1 S).toSection x))
    (TensorRSSpace.toModel ((covGrad g 0 1 T).toSection x)) = _
  rw [← tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad,
    tensorCovDerivInner_eq_dirichletPoint]

/-- The native covariant-gradient norm of a core is its actual physical energy. -/
theorem energy_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) :
    energy g (smoothToTensorH1Compl g 0 1 ⟨S⟩) =
      ∫ x, dirichletPoint g (coreSection g S) (coreSection g S) x ∂volume g := by
  rw [energy, tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    ← real_inner_self_eq_norm_sq, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  change tensorInnerPointwise g 0 2 x
    (TensorRSSpace.toModel ((covGrad g 0 1 S).toSection x))
    (TensorRSSpace.toModel ((covGrad g 0 1 S).toSection x)) = _
  rw [← tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad,
    tensorCovDerivInner_eq_dirichletPoint]

/-- All compact-core physical and support laws hold for the constructed action. -/
theorem coreLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : CoreLaws g (coreJ g) := by
  refine ⟨coreSection_coreJ g, coreJ_coreJ g, coreJ_support g, smooth_coreSection g,
    ?_, integrable_core_pair g, integrable_core_dirichlet g, core_inner_eq_integral g,
    ?_, energy_core g⟩
  · intro a ha hc
    exact ⟨compactCovectorTensor g a ha hc, coreSection_compactCovectorTensor g a ha hc⟩
  · intro S T
    exact funext (tensorCovDerivInner_eq_dirichletPoint g S T)

/-- Canonical J preserves the native compact-core mass inner product. -/
theorem coreJ_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (S T : SmoothCcTensor g 0 1) :
    ⟪coreJ g S, coreJ g T⟫_ℝ = ⟪S, T⟫_ℝ := by
  rw [← UniformSpace.Completion.inner_coe (coreJ g S) (coreJ g T),
    ← UniformSpace.Completion.inner_coe S T, core_inner_eq_integral, core_inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [coreSection_coreJ, coreSection_coreJ]
  exact pair_jstar g hg x _ _

/-- The actual canonical core action is a mass isometry. -/
def coreJIsometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) : SmoothCcTensor g 0 1 →ₗᵢ[ℝ] SmoothCcTensor g 0 1 where
  toLinearMap := coreJ g
  norm_map' S := by
    have h := coreJ_inner g hg S S
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (coreJ g S), norm_nonneg S]

/-- The canonical action on the existing native L² completion. -/
def l2J (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalKahler.Hermitian g) :
    TensorL2 0 1 g →ₗᵢ[ℝ] TensorL2 0 1 g :=
  (UniformSpace.Completion.toComplₗᵢ.comp (coreJIsometry g hg)).fromCompletion

/-- The completed action has the original compact-core values. -/
theorem l2J_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (S : SmoothCcTensor g 0 1) :
    l2J g hg (S : TensorL2 0 1 g) = (coreJ g S : TensorL2 0 1 g) :=
  LinearIsometry.fromCompletion_apply_coe
    (UniformSpace.Completion.toComplₗᵢ.comp (coreJIsometry g hg)) S

/-- The native L² action squares to minus identity by actual dense-core extension. -/
theorem l2J_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (a : TensorL2 0 1 g) :
    l2J g hg (l2J g hg a) = -a := by
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((l2J g hg).continuous.comp (l2J g hg).continuous) continuous_neg
  | ih S => rw [l2J_core, l2J_core, coreJ_coreJ, UniformSpace.Completion.coe_neg]

/-- The native L² action is onto; its inverse is the negative of itself. -/
def l2JEquiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalKahler.Hermitian g) :
    TensorL2 0 1 g ≃ₗᵢ[ℝ] TensorL2 0 1 g :=
  LinearIsometryEquiv.ofSurjective (l2J g hg) fun a =>
    ⟨-l2J g hg a, by rw [map_neg, l2J_sq, neg_neg]⟩

/-- The canonical inverse has the exact expected sign. -/
theorem l2JEquiv_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (a : TensorL2 0 1 g) :
    (l2JEquiv g hg).symm a = -l2JEquiv g hg a := by
  apply (l2JEquiv g hg).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_neg]
  change a = -l2J g hg (l2J g hg a)
  rw [l2J_sq, neg_neg]

/-- Continuous native maps with the same genuine core action agree everywhere. -/
theorem l2J_unique (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (K : TensorL2 0 1 g →L[ℝ] TensorL2 0 1 g)
    (hK : ∀ S : SmoothCcTensor g 0 1, K (S : TensorL2 0 1 g) = (coreJ g S : TensorL2 0 1 g)) :
    K = (l2JEquiv g hg).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext a
  induction a using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq K.continuous (l2JEquiv g hg).continuous
  | ih S => exact (hK S).trans (l2J_core g hg S).symm

/-- The same pointwise core action, now in the existing native H¹ core. -/
def coreH1J (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    SmoothCcTensorH1 g 0 1 →ₗ[ℝ] SmoothCcTensorH1 g 0 1 where
  toFun S := ⟨coreJ g S.toCcTensor⟩
  map_add' S T := SmoothCcTensorH1.ext ((coreJ g).map_add S.toCcTensor T.toCcTensor)
  map_smul' t S := SmoothCcTensorH1.ext ((coreJ g).map_smul t S.toCcTensor)

/-- Parallel canonical J preserves the physical H¹ core inner product. -/
theorem coreH1J_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (S T : SmoothCcTensorH1 g 0 1) :
    ⟪coreH1J g S, coreH1J g T⟫_ℝ = ⟪S, T⟫_ℝ := by
  rw [SmoothCcTensorH1.inner_def, SmoothCcTensorH1.inner_def, tensorH1Inner_def,
    tensorH1Inner_def]
  change ⟪coreJ g S.toCcTensor, coreJ g T.toCcTensor⟫_ℝ +
      (∫ x, tensorCovDerivPointwiseInner g 0 1 (coreJ g S.toCcTensor)
        (coreJ g T.toCcTensor) x ∂volume g) =
    ⟪S.toCcTensor, T.toCcTensor⟫_ℝ +
      ∫ x, tensorCovDerivPointwiseInner g 0 1 S.toCcTensor T.toCcTensor x ∂volume g
  rw [coreJ_inner g hg.1]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [tensorCovDerivInner_eq_dirichletPoint, tensorCovDerivInner_eq_dirichletPoint,
    coreSection_coreJ, coreSection_coreJ]
  exact dirichletPoint_jstar g hg _ _ (smooth_coreSection g _) (smooth_coreSection g _) x

/-- The original H¹ core action is an isometry for mass plus connection energy. -/
def coreH1JIsometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    SmoothCcTensorH1 g 0 1 →ₗᵢ[ℝ] SmoothCcTensorH1 g 0 1 where
  toLinearMap := coreH1J g
  norm_map' S := by
    have h := coreH1J_inner g hg S S
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (coreH1J g S), norm_nonneg S]

/-- Canonical J on the actual native minimal H¹ completion. -/
def h1J (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    TensorH1Compl g 0 1 →ₗᵢ[ℝ] TensorH1Compl g 0 1 :=
  (UniformSpace.Completion.toComplₗᵢ.comp (coreH1JIsometry g hg)).fromCompletion

/-- The native H¹ extension has the original compact-core values. -/
theorem h1J_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (S : SmoothCcTensorH1 g 0 1) :
    h1J g hg (smoothToTensorH1Compl g 0 1 S) =
      smoothToTensorH1Compl g 0 1 (coreH1J g S) :=
  LinearIsometry.fromCompletion_apply_coe
    (UniformSpace.Completion.toComplₗᵢ.comp (coreH1JIsometry g hg)) S

/-- The native H¹ action squares to minus the identity. -/
theorem h1J_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (a : TensorH1Compl g 0 1) : h1J g hg (h1J g hg a) = -a := by
  induction a using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((h1J g hg).continuous.comp (h1J g hg).continuous) continuous_neg
  | ih S =>
    change h1J g hg (h1J g hg (smoothToTensorH1Compl g 0 1 S)) =
      -smoothToTensorH1Compl g 0 1 S
    rw [h1J_core, h1J_core, ← map_neg]
    congr 1
    exact SmoothCcTensorH1.ext (coreJ_coreJ g S.toCcTensor)

/-- Canonical J is an onto isometry of the native minimal H¹ space. -/
def h1JEquiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    TensorH1Compl g 0 1 ≃ₗᵢ[ℝ] TensorH1Compl g 0 1 :=
  LinearIsometryEquiv.ofSurjective (h1J g hg) fun a =>
    ⟨-h1J g hg a, by rw [map_neg, h1J_sq, neg_neg]⟩

/-- The H¹ inverse has the canonical negative sign. -/
theorem h1JEquiv_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (a : TensorH1Compl g 0 1) :
    (h1JEquiv g hg).symm a = -h1JEquiv g hg a := by
  apply (h1JEquiv g hg).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_neg]
  change a = -h1J g hg (h1J g hg a)
  rw [h1J_sq, neg_neg]

/-- Native H¹-to-L² inclusion commutes with the actual canonical actions. -/
theorem h1J_l2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (a : TensorH1Compl g 0 1) :
    TensorH1ComplToTensorL2 g 0 1 (h1JEquiv g hg a) =
      l2JEquiv g hg.1 (TensorH1ComplToTensorL2 g 0 1 a) := by
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((TensorH1ComplToTensorL2 g 0 1).continuous.comp (h1JEquiv g hg).continuous)
      ((l2JEquiv g hg.1).continuous.comp (TensorH1ComplToTensorL2 g 0 1).continuous)
  | ih S =>
    change TensorH1ComplToTensorL2 g 0 1 (h1J g hg (smoothToTensorH1Compl g 0 1 S)) =
      l2J g hg.1 (TensorH1ComplToTensorL2 g 0 1 (smoothToTensorH1Compl g 0 1 S))
    rw [h1J_core, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, l2J_core]
    rfl

/-- Mass and connection energy are the actual native H¹ norm squared. -/
theorem h1_norm_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : TensorH1Compl g 0 1) :
    ‖a‖ ^ 2 = ‖TensorH1ComplToTensorL2 g 0 1 a‖ ^ 2 + energy g a := by
  induction a using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_norm.pow 2)
      (((TensorH1ComplToTensorL2 g 0 1).continuous.norm.pow 2).add
        ((tensorCovGradL2Compl g 0 1).continuous.norm.pow 2))
  | ih S =>
    change ‖smoothToTensorH1Compl g 0 1 S‖ ^ 2 =
      ‖TensorH1ComplToTensorL2 g 0 1 (smoothToTensorH1Compl g 0 1 S)‖ ^ 2 +
      energy g (smoothToTensorH1Compl g 0 1 ⟨S.toCcTensor⟩)
    rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, energy_core,
      smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, SmoothCcTensorH1.norm_sq_eq_inner_self,
      SmoothCcTensor.norm_sq_eq_inner_self, tensorH1Inner_def]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (tensorCovDerivInner_eq_dirichletPoint g _ _)

/-- Canonical J preserves the native connection energy separately from the mass. -/
theorem h1J_energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (a : TensorH1Compl g 0 1) :
    energy g (h1JEquiv g hg a) = energy g a := by
  have h := h1_norm_sq g (h1JEquiv g hg a)
  rw [LinearIsometryEquiv.norm_map, h1J_l2, LinearIsometryEquiv.norm_map] at h
  linarith [h1_norm_sq g a]

/-- Polarization gives preservation of the full native gradient pairing. -/
theorem h1J_gradient_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (a b : TensorH1Compl g 0 1) :
    ⟪tensorCovGradL2Compl g 0 1 (h1JEquiv g hg a),
      tensorCovGradL2Compl g 0 1 (h1JEquiv g hg b)⟫_ℝ =
    ⟪tensorCovGradL2Compl g 0 1 a, tensorCovGradL2Compl g 0 1 b⟫_ℝ := by
  have h := h1J_energy g hg (a + b)
  have ha := h1J_energy g hg a
  have hb := h1J_energy g hg b
  simp only [energy, map_add, norm_add_sq_real] at h ha hb
  linarith

/-- The actual compact cores are dense in the existing H¹ completion. -/
theorem denseRange_coreH1 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    DenseRange (fun S : SmoothCcTensor g 0 1 => smoothToTensorH1Compl g 0 1 ⟨S⟩) := by
  apply (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensorH1 g 0 1)).mono
  rintro a ⟨S, rfl⟩
  exact ⟨S.toCcTensor, rfl⟩

/-- Native H¹ has dense image in native covector L². -/
theorem denseRange_h1_l2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    DenseRange (TensorH1ComplToTensorL2 g 0 1) := by
  apply (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g 0 1)).mono
  rintro a ⟨S, rfl⟩
  exact ⟨smoothToTensorH1Compl g 0 1 ⟨S⟩,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 1 _⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- In real model dimension zero every actual compact covector core is zero. -/
theorem core_eq_zero_of_finrank_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 0) (S : SmoothCcTensor g 0 1) : S = 0 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hd
  apply coreSection_injective g
  funext x
  ext v
  let : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := by
    change Subsingleton E
    infer_instance
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv, map_zero, map_zero]

/-- The zero-dimensional native covector H¹ completion is literally trivial. -/
theorem h1_eq_zero_of_finrank_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 0) (a : TensorH1Compl g 0 1) : a = 0 := by
  induction a using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq continuous_id continuous_const
  | ih S =>
    have hS : S = 0 := SmoothCcTensorH1.ext (core_eq_zero_of_finrank_zero g hd S.toCcTensor)
    rw [hS, UniformSpace.Completion.coe_zero]

/-- The native compact Green test is defined also in model dimension zero. -/
def h1GreenTest (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : SmoothCcTensor g 0 1) :
    SmoothCcTensor g 0 1 :=
  if h : Module.finrank ℝ E = 0 then S else
    letI : NeZero (Module.finrank ℝ E) := ⟨h⟩
    S - DifferentialGeometry.Analysis.Elliptic.rawTensorConnLapSmooth g 0 1 S

private theorem green_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NeZero (Module.finrank ℝ E)] (S T : SmoothCcTensor g 0 1) :
    ⟪smoothToTensorH1Compl g 0 1 ⟨S⟩, smoothToTensorH1Compl g 0 1 ⟨T⟩⟫_ℝ =
      ⟪((S - DifferentialGeometry.Analysis.Elliptic.rawTensorConnLapSmooth g 0 1 S :
        SmoothCcTensor g 0 1) : TensorL2 0 1 g), (T : TensorL2 0 1 g)⟫_ℝ := by
  rw [smoothToTensorH1Compl_apply, smoothToTensorH1Compl_apply,
    UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def, tensorH1Inner_def]
  change tensorL2Inner g 0 1 S.toFun T.toFun +
    (∫ x, tensorCovDerivPointwiseInner g 0 1 S T x ∂volume g) = _
  unfold CanonicalCovectorJOriginal.volume
  open DifferentialGeometry.Analysis.Elliptic in
    rw [← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner,
      tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs,
    UniformSpace.Completion.coe_sub, inner_sub_left,
    UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  ring

/-- Actual compact Green tests identify native H¹ pairings against every completed covector. -/
theorem h1_inner_greenTest (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) (a : TensorH1Compl g 0 1) :
    ⟪smoothToTensorH1Compl g 0 1 ⟨S⟩, a⟫_ℝ =
      ⟪(h1GreenTest g S : TensorL2 0 1 g), TensorH1ComplToTensorL2 g 0 1 a⟫_ℝ := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [h1_eq_zero_of_finrank_zero g hd a, map_zero, inner_zero_right, inner_zero_right]
  let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (TensorH1ComplToTensorL2 g 0 1).continuous)) ?_
  intro T
  change ⟪smoothToTensorH1Compl g 0 1 ⟨S⟩, smoothToTensorH1Compl g 0 1 T⟫_ℝ =
    ⟪(h1GreenTest g S : TensorL2 0 1 g),
      TensorH1ComplToTensorL2 g 0 1 (smoothToTensorH1Compl g 0 1 T)⟫_ℝ
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  simp only [h1GreenTest, dite_eq_right hd]
  exact green_core g S T.toCcTensor

/-- The actual native minimal H¹-to-L² covector map is injective. -/
theorem h1_l2_injective (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Function.Injective (TensorH1ComplToTensorL2 g 0 1) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply ext_inner_left ℝ
  intro b
  have hz : (fun b : TensorH1Compl g 0 1 => ⟪b, a⟫_ℝ) = fun _ => 0 := by
    apply (denseRange_coreH1 g).equalizer
      (continuous_id.inner continuous_const) continuous_const
    funext S
    change ⟪smoothToTensorH1Compl g 0 1 ⟨S⟩, a⟫_ℝ = 0
    rw [h1_inner_greenTest, ha, inner_zero_right]
  simpa only [inner_zero_right] using congrFun hz b

private def joint (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    TensorH1Compl g 0 1 →L[ℝ] TensorL2 0 1 g × TensorL2 0 2 g :=
  (TensorH1ComplToTensorL2 g 0 1).prod (tensorCovGradL2Compl g 0 1)

private theorem joint_antilipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    AntilipschitzWith 2 (joint g) := by
  apply (joint g).antilipschitz_of_bound
  intro a
  change ‖a‖ ≤ (2 : ℝ) * ‖(TensorH1ComplToTensorL2 g 0 1 a, tensorCovGradL2Compl g 0 1 a)‖
  rw [Prod.norm_def]
  have h := h1_norm_sq g a
  change ‖a‖ ^ 2 = ‖TensorH1ComplToTensorL2 g 0 1 a‖ ^ 2 +
    ‖tensorCovGradL2Compl g 0 1 a‖ ^ 2 at h
  have hx := norm_nonneg (TensorH1ComplToTensorL2 g 0 1 a)
  have hy := norm_nonneg (tensorCovGradL2Compl g 0 1 a)
  have hm₁ := le_max_left ‖TensorH1ComplToTensorL2 g 0 1 a‖ ‖tensorCovGradL2Compl g 0 1 a‖
  have hm₂ := le_max_right ‖TensorH1ComplToTensorL2 g 0 1 a‖ ‖tensorCovGradL2Compl g 0 1 a‖
  have hs : ‖a‖ ≤ ‖TensorH1ComplToTensorL2 g 0 1 a‖ + ‖tensorCovGradL2Compl g 0 1 a‖ := by
    nlinarith [norm_nonneg a, mul_nonneg hx hy]
  linarith

/-- The graph of the native minimal covariant derivative is closed in the actual L² pair. -/
theorem h1_covariant_graph_closed (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    IsClosed {p : TensorL2 0 1 g × TensorL2 0 2 g | ∃ a : TensorH1Compl g 0 1,
      TensorH1ComplToTensorL2 g 0 1 a = p.1 ∧ tensorCovGradL2Compl g 0 1 a = p.2} := by
  have he : {p : TensorL2 0 1 g × TensorL2 0 2 g | ∃ a : TensorH1Compl g 0 1,
      TensorH1ComplToTensorL2 g 0 1 a = p.1 ∧ tensorCovGradL2Compl g 0 1 a = p.2} =
      range (joint g) := by
    ext p
    constructor
    · rintro ⟨a, ha, hb⟩
      exact ⟨a, Prod.ext ha hb⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  rw [he]
  exact (joint_antilipschitz g).isClosed_range (joint g).uniformContinuous

/-- Every native H¹ covector has an actual compact-core approximating sequence. -/
theorem h1_exists_core_sequence (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : TensorH1Compl g 0 1) :
    ∃ S : ℕ → SmoothCcTensor g 0 1,
      Tendsto (fun n => smoothToTensorH1Compl g 0 1 ⟨S n⟩) atTop (𝓝 a) := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_coreH1 g a)
  choose S hS using hv
  refine ⟨S, ?_⟩
  convert ht using 1
  funext n
  exact hS n

/-- The canonical action preserves whole core-sequence limits. -/
theorem h1J_tendsto (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (S : ℕ → SmoothCcTensor g 0 1) (a : TensorH1Compl g 0 1)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 1 ⟨S n⟩) atTop (𝓝 a)) :
    Tendsto (fun n => smoothToTensorH1Compl g 0 1 ⟨coreJ g (S n)⟩)
      atTop (𝓝 (h1JEquiv g hg a)) := by
  have h := ((h1J g hg).continuous.tendsto a).comp hS
  change Tendsto (fun n => smoothToTensorH1Compl g 0 1 ⟨coreJ g (S n)⟩)
    atTop (𝓝 (h1J g hg a))
  simpa only [Function.comp_def, h1J_core, coreH1J, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- The actual continuous H¹ action is uniquely prescribed by its core values. -/
theorem h1J_unique (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (K : TensorH1Compl g 0 1 →L[ℝ] TensorH1Compl g 0 1)
    (hK : ∀ S : SmoothCcTensor g 0 1, K (smoothToTensorH1Compl g 0 1 ⟨S⟩) =
      smoothToTensorH1Compl g 0 1 ⟨coreJ g S⟩) :
    K = (h1JEquiv g hg).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext a
  apply congrFun ((denseRange_coreH1 g).equalizer K.continuous (h1JEquiv g hg).continuous _) a
  funext S
  exact (hK S).trans (h1J_core g hg ⟨S⟩).symm

/-- All native completion, energy, graph, density and uniqueness laws for canonical J. -/
theorem completionLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    CompletionLaws g (coreJ g) (l2JEquiv g hg.1) (h1JEquiv g hg) := by
  exact ⟨l2J_core g hg.1, fun S => h1J_core g hg ⟨S⟩, l2J_sq g hg.1,
    h1J_sq g hg, l2JEquiv_symm g hg.1, h1JEquiv_symm g hg, h1J_l2 g hg,
    h1_norm_sq g, h1J_energy g hg, h1J_gradient_inner g hg, h1_l2_injective g,
    denseRange_h1_l2 g, denseRange_coreH1 g, h1_covariant_graph_closed g,
    h1_exists_core_sequence g, h1J_tendsto g hg, l2J_unique g hg.1, h1J_unique g hg⟩

omit [SigmaCompactSpace M] in
/-- Ricci composition of an actual smooth covector is smooth in the native bundle. -/
theorem smooth_ricciComp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : Section (E := E) (M := M)) (ha : Smooth a) :
    Smooth (fun x => (a x).comp (ricciSharp g x)) :=
  ha.clm_bundle_comp (ricciSharp_contMDiff g)

omit [SigmaCompactSpace M] in
/-- Ricci composition cannot enlarge the actual compact support. -/
theorem support_ricciComp_subset (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : Section (E := E) (M := M)) :
    sectionSupport (fun x => (a x).comp (ricciSharp g x)) ⊆ sectionSupport a := by
  apply closure_mono
  intro x hx
  change a x ≠ 0
  intro h
  apply hx
  change (a x).comp (ricciSharp g x) = 0
  rw [h, ContinuousLinearMap.zero_comp]

/-- Compact actual covectors produce Ricci-integrable pairings without a global curvature bound. -/
theorem integrable_core_ricciPair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S T : SmoothCcTensor g 0 1) :
    Integrable (fun x => ricciPair g x (coreSection g S x) (coreSection g T x)) (volume g) := by
  let a := fun x => (coreSection g S x).comp (ricciSharp g x)
  have ha : Smooth a := smooth_ricciComp g _ (smooth_coreSection g S)
  have hc : IsCompact (sectionSupport a) :=
    (show IsCompact (sectionSupport (coreSection g S)) by
      rw [tensorCovector_support]; exact S.hasCompactSupport).of_isClosed_subset
        isClosed_closure (support_ricciComp_subset g _)
  have h := integrable_core_pair g (compactCovectorTensor g a ha hc) T
  rw [coreSection_compactCovectorTensor] at h
  exact h

/-- Exact integrability and representative independence for the physical Ricci pairing. -/
theorem ricciIntegralContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) : RicciIntegralContract g := by
  have he (a b : Section (E := E) (M := M)) :
      (fun x => ricciPair g x (jstar a x) (jstar b x)) =
        fun x => ricciPair g x (a x) (b x) :=
    funext (fun x => ricciPair_jstar g hg x (a x) (b x))
  refine ⟨?_, ?_, integrable_core_ricciPair g, ?_⟩
  · intro a b
    rw [he a b]
  · intro a b _
    rw [he a b]
  · intro a b a' b' ha hb hi
    have h : (fun x => ricciPair g x (a.section x) (b.section x)) =ᵐ[volume g]
        fun x => ricciPair g x (a'.section x) (b'.section x) := by
      filter_upwards [ha, hb] with x hx hy
      rw [hx, hy]
    exact ⟨hi.congr h, integral_congr_ae h⟩

omit [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
/-- Countably many actual smooth orthonormal neighborhoods cover the original manifold. -/
theorem exists_frame_centers [Nonempty M] :
    ∃ c : ℕ → M, ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n) := by
  classical
  obtain ⟨s, hs, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun a : M => smoothOrthoOpen (I := 𝓘(ℝ, E)) a)
    (fun a => smoothOrthoOpen_open a)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_smoothOrthoOpen x⟩)
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨hy, _⟩ := mem_iUnion.mp hy
    exact ⟨y, hy⟩
  obtain ⟨c, hc⟩ := hs.exists_eq_range hne
  refine ⟨c, fun x => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
  obtain ⟨hy, hx⟩ := mem_iUnion.mp hy
  rw [hc] at hy
  obtain ⟨n, rfl⟩ := hy
  exact ⟨n, hx⟩

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
/-- Evaluation on any actual continuous tangent section is continuous on the covector bundle. -/
theorem continuous_covector_evaluation
    (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (hV : Continuous (fun x => TotalSpace.mk' E x (V x))) :
    Continuous (fun z : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) =>
      z.2 (V z.1)) := by
  let : @FiberBundle M E _ _ (TangentSpace 𝓘(ℝ, E)) _
      (fun x => (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M x).toUniformSpace.toTopologicalSpace) :=
    TangentSpace.fiberBundle (I := 𝓘(ℝ, E))
  let : @VectorBundle ℝ M E (TangentSpace 𝓘(ℝ, E)) _
      (fun x => (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M x).toAddCommMonoid)
      (fun x => (normedSpaceTangentSpace 𝓘(ℝ, E) M x).toModule) _ _ _ _
      (fun x => (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M x).toUniformSpace.toTopologicalSpace)
      inferInstance := TangentSpace.vectorBundle (I := 𝓘(ℝ, E))
  have hproj : Continuous
      (fun z : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) => z.1) :=
    FiberBundle.continuous_proj (E →L[ℝ] ℝ) (Covector (E := E) (M := M))
  have he : Continuous
      (fun z : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.1 (z.2 (V z.1))) :=
    Continuous.clm_bundle_apply (F₁ := E) (F₂ := ℝ) continuous_id (hV.comp hproj)
  exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp he)

/-- A raw measurable physical covector has measurable coefficients against each smooth field. -/
theorem aemeasurable_raw_evaluation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : RawL2 g) (V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (hV : Continuous (fun x => TotalSpace.mk' E x (V x))) :
    AEMeasurable (fun x => a.section x (V x)) (volume g) := by
  let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
  exact (continuous_covector_evaluation V hV).measurable.comp_aemeasurable a.measurable

/-- Finite real coordinates for the physical covector fibers. -/
abbrev CoordinateSpace := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The least member of an actual countable orthonormal cover containing the point. -/
def frameIndex (c : ℕ → M)
    (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) (x : M) : ℕ := by
  classical
  exact Nat.find (hc x)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The selected frame is orthonormal at its actual base point, including dimension zero. -/
theorem selected_frame_orthonormal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (smoothOrthoFrame g (c (frameIndex c hc x)) j x) =
        if i = j then (1 : ℝ) else 0 := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  apply smoothOrthoFrame_orthonormal
  exact interior_subset (Nat.find_spec (hc x))

/-- Actual fiber coordinates use evaluation on a measurable selected orthonormal frame. -/
def fiberCoordinates (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (x : M) : Covector (E := E) x →ₗ[ℝ] CoordinateSpace (E := E) where
  toFun a := WithLp.toLp 2 (fun i => a (smoothOrthoFrame g (c (frameIndex c hc x)) i x))
  map_add' a b := by ext i; rfl
  map_smul' t a := by ext i; rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- Physical covector pairing is the ordinary Euclidean pairing in these coordinates. -/
theorem pair_eq_coordinate_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (x : M) (a b : Covector (E := E) x) :
    pair g x a b = ⟪fiberCoordinates g c hc x a, fiberCoordinates g c hc x b⟫_ℝ := by
  have hp : pair g x a b = g.inner x
      (Geometry.Operator.metricSharp g x a.toLinearMap)
      (Geometry.Operator.metricSharp g x b.toLinearMap) :=
    (Geometry.Operator.inner_metricSharp g x a.toLinearMap _).symm
  rw [hp]
  rw [g_inner_eq_orthonormal_parseval_sum g x _ _
    (fun i => smoothOrthoFrame g (c (frameIndex c hc x)) i x)
    (selected_frame_orthonormal g c hc x)]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Geometry.Operator.inner_metricSharp, g.symm, Geometry.Operator.inner_metricSharp]
  change a _ * b _ = b _ * a _
  exact mul_comm _ _

/-- Reconstruction uses the metric duals of the same genuine frame. -/
def fiberReconstruct (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (x : M) (v : CoordinateSpace (E := E)) : Covector (E := E) x :=
  ∑ i, v i • g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)

omit [T2Space M] [SigmaCompactSpace M] in
/-- Reconstruction recovers the original physical covector, without a trivial-bundle premise. -/
theorem reconstruct_coordinates (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (x : M) (a : Covector (E := E) x) :
    fiberReconstruct g c hc x (fiberCoordinates g c hc x a) = a := by
  ext v
  have h := g_inner_eq_orthonormal_parseval_sum g x
    (Geometry.Operator.metricSharp g x a.toLinearMap) v
    (fun i => smoothOrthoFrame g (c (frameIndex c hc x)) i x)
    (selected_frame_orthonormal g c hc x)
  simp only [Geometry.Operator.inner_metricSharp] at h
  simp only [fiberReconstruct, sum_apply, smul_apply, smul_eq_mul]
  change (∑ i, a (smoothOrthoFrame g (c (frameIndex c hc x)) i x) *
    g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x) v) = a v
  exact h.symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- Every Euclidean coefficient vector gives the expected actual covector coefficients. -/
theorem coordinates_reconstruct (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (x : M) (v : CoordinateSpace (E := E)) :
    fiberCoordinates g c hc x (fiberReconstruct g c hc x v) = v := by
  classical
  ext j
  change (∑ i, v i • g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x))
    (smoothOrthoFrame g (c (frameIndex c hc x)) j x) = v j
  simp only [sum_apply, smul_apply, smul_eq_mul,
    selected_frame_orthonormal]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The physical covector fiber is linearly identified with its actual orthonormal coordinates. -/
def fiberCoordinateEquiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (x : M) : Covector (E := E) x ≃ₗ[ℝ] CoordinateSpace (E := E) :=
  { fiberCoordinates g c hc x with
    invFun := fiberReconstruct g c hc x
    left_inv := reconstruct_coordinates g c hc x
    right_inv := coordinates_reconstruct g c hc x }

omit [SigmaCompactSpace M] in
/-- The orthonormal coordinate map is Borel on the original covector total space. -/
theorem measurable_fiberCoordinates (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
    Measurable (fun z : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) =>
      fiberCoordinates g c hc z.1 z.2) := by
  classical
  let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
  change Measurable (fun z : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) =>
    WithLp.toLp 2 (fun i => z.2 (smoothOrthoFrame g (c (Nat.find (hc z.1))) i z.1)))
  refine Measurable.find (f := fun n (z : TotalSpace (E →L[ℝ] ℝ)
      (Covector (E := E) (M := M))) => WithLp.toLp 2
    (fun i : Fin (Module.finrank ℝ E) => z.2 (smoothOrthoFrame g (c n) i z.1)))
    (p := fun n z => z.1 ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) ?_ ?_ (fun z => hc z.1)
  · intro n
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ)).measurable.comp
    apply Measurable.of_eval
    intro i
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact (continuous_covector_evaluation _
      (smoothOrthoFrame_smooth g (c n) i).continuous).measurable
  · intro n
    exact (smoothOrthoOpen_open (I := 𝓘(ℝ, E)) (c n)).measurableSet.preimage
      (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (Covector (E := E) (M := M))).measurable

/-- Raw physical square mass gives actual square-integrable Euclidean coordinates. -/
theorem raw_coordinates_memLp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a : RawL2 g) : MemLp (fun x => fiberCoordinates g c hc x (a.section x)) 2 (volume g) := by
  let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
  let q : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) →
      CoordinateSpace (E := E) := fun z => fiberCoordinates g c hc z.1 z.2
  let aTotal : M → TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) :=
    fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (a.section x)
  have hq : Measurable q := measurable_fiberCoordinates g c hc
  have ha : AEMeasurable aTotal (volume g) := a.measurable
  have hm : AEMeasurable (q ∘ aTotal) (volume g) :=
    Measurable.comp_aemeasurable (f := aTotal) (g := q) hq ha
  change MemLp (q ∘ aTotal) 2 (volume g)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  convert a.finite_mass using 1
  funext x
  rw [pair_eq_coordinate_inner g c hc, real_inner_self_eq_norm_sq]
  rfl


omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
/-- Finite combinations of continuous covectors vary continuously with their coefficients. -/
theorem continuous_covector_combination
    (a : Fin (Module.finrank ℝ E) → Section (E := E) (M := M))
    (ha : ∀ i, Continuous (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (a i x))) :
    Continuous (fun z : M × CoordinateSpace (E := E) =>
      TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (∑ i, z.2 i • a i z.1)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  let e := trivializationAt (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) z₀.1
  have hi (i : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun z : M × CoordinateSpace (E := E) =>
        (e (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (a i z.1))).2) z₀ :=
    ((FiberBundle.continuousAt_section (E →L[ℝ] ℝ) z₀.1).mp
      (ha i).continuousAt).comp continuous_fst.continuousAt
  have hs : ContinuousAt (fun z : M × CoordinateSpace (E := E) =>
      ∑ i, z.2 i • (e (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (a i z.1))).2) z₀ := by
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_apply i).comp ((PiLp.continuous_ofLp 2
      (fun _ : Fin (Module.finrank ℝ E) => ℝ)).comp continuous_snd)).continuousAt.smul (hi i)
  apply hs.congr_of_eventuallyEq
  have he : ∀ᶠ z : M × CoordinateSpace (E := E) in 𝓝 z₀, z.1 ∈ e.baseSet :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ z₀.1))
  filter_upwards [he] with z hz
  change (e (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (∑ i, z.2 i • a i z.1))).2 = _
  have hmap := e.coe_linearMapAt_of_mem (R := ℝ) hz
  have hlinear : (e.linearMapAt ℝ z.1) (∑ i, z.2 i • a i z.1) =
      ∑ i, z.2 i • (e.linearMapAt ℝ z.1) (a i z.1) := by
    simp only [map_sum, map_smul]
  simp only [hmap] at hlinear
  exact hlinear

omit [SigmaCompactSpace M] in
/-- Metric duals of the globally smooth orthonormal-frame fields are continuous sections. -/
theorem continuous_flat_frame (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (p : M) (i : Fin (Module.finrank ℝ E)) :
    Continuous (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x
      (g.inner x (smoothOrthoFrame g p i x))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact (g.contMDiff.clm_bundle_apply (smoothOrthoFrame_smooth g p i)).continuous

omit [SigmaCompactSpace M] in
/-- Reconstruction is measurable on the original manifold and the Euclidean coefficient space. -/
theorem measurable_fiberReconstruct (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
    Measurable (fun z : M × CoordinateSpace (E := E) =>
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := Covector (E := E) (M := M)) z.1
        (fiberReconstruct g c hc z.1 z.2)) := by
  classical
  let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
  change Measurable (fun z : M × CoordinateSpace (E := E) =>
    TotalSpace.mk' (E →L[ℝ] ℝ) (E := Covector (E := E) (M := M)) z.1
      (∑ i, z.2 i • g.inner z.1 (smoothOrthoFrame g (c (Nat.find (hc z.1))) i z.1)))
  refine Measurable.find (f := fun n (z : M × CoordinateSpace (E := E)) =>
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := Covector (E := E) (M := M)) z.1
        (∑ i, z.2 i • g.inner z.1 (smoothOrthoFrame g (c n) i z.1)))
    (p := fun n z => z.1 ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) ?_ ?_ (fun z => hc z.1)
  · intro n
    exact (continuous_covector_combination _ (continuous_flat_frame g (c n))).measurable
  · intro n
    exact (smoothOrthoOpen_open (I := 𝓘(ℝ, E)) (c n)).measurableSet.preimage
      measurable_fst


/-- Square-integrable coefficients determine an actual physical raw covector. -/
def rawOfCoordinates (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (u : M → CoordinateSpace (E := E)) (hu : MemLp u 2 (volume g)) : RawL2 g where
  «section» x := fiberReconstruct g c hc x (u x)
  measurable := by
    let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
    let q : M × CoordinateSpace (E := E) →
        TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) :=
      fun z => TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (fiberReconstruct g c hc z.1 z.2)
    have hq : Measurable q := measurable_fiberReconstruct g c hc
    have hu' : AEMeasurable (fun x => (x, u x)) (volume g) :=
      measurable_id.aemeasurable.prodMk hu.aestronglyMeasurable.aemeasurable
    exact Measurable.comp_aemeasurable (g := q) hq hu'
  finite_mass := by
    have h := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    convert h using 1
    funext x
    rw [pair_eq_coordinate_inner g c hc, coordinates_reconstruct, real_inner_self_eq_norm_sq]

/-- A raw physical section has its actual L² class of measurable orthonormal coefficients. -/
def rawCoordinateLp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a : RawL2 g) : Lp (CoordinateSpace (E := E)) 2 (volume g) :=
  (raw_coordinates_memLp g c hc a).toLp (fun x => fiberCoordinates g c hc x (a.section x))

/-- Equality of coefficient L² classes is exactly equality of actual fibers almost everywhere. -/
theorem rawCoordinateLp_eq_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a b : RawL2 g) : rawCoordinateLp g c hc a = rawCoordinateLp g c hc b ↔
      ∀ᵐ x ∂volume g, a.section x = b.section x := by
  rw [rawCoordinateLp, rawCoordinateLp, MemLp.toLp_eq_toLp_iff]
  constructor
  · intro h
    exact h.mono fun x hx => (fiberCoordinateEquiv g c hc x).injective hx
  · intro h
    exact h.mono fun x hx => congrArg (fiberCoordinates g c hc x) hx

/-- The actual covector quotient is bijective with the complete coordinate L² space. -/
def physicalCoordinateEquiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    PhysicalL2 g ≃ Lp (CoordinateSpace (E := E)) 2 (volume g) where
  toFun := Quotient.lift (rawCoordinateLp g c hc)
    (fun a b h => (rawCoordinateLp_eq_iff g c hc a b).mpr h)
  invFun u := rawClass g (rawOfCoordinates g c hc u (Lp.memLp u))
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro a
    apply Quotient.sound
    filter_upwards [(raw_coordinates_memLp g c hc a).coeFn_toLp] with x hx
    change fiberReconstruct g c hc x (rawCoordinateLp g c hc a x) = a.section x
    change rawCoordinateLp g c hc a x = fiberCoordinates g c hc x (a.section x) at hx
    rw [hx, reconstruct_coordinates]
  right_inv u := by
    apply Lp.ext
    filter_upwards [(raw_coordinates_memLp g c hc
      (rawOfCoordinates g c hc u (Lp.memLp u))).coeFn_toLp] with x hx
    change rawCoordinateLp g c hc (rawOfCoordinates g c hc u (Lp.memLp u)) x = u x
    exact hx.trans (coordinates_reconstruct g c hc x (u x))


/-- The quotient norm and addition are transported from its genuine coordinate realization. -/
abbrev physicalNormedAddCommGroup (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    NormedAddCommGroup (PhysicalL2 g) :=
  (physicalCoordinateEquiv g c hc).normedAddCommGroup

/-- Scalar multiplication on the actual quotient agrees with its coordinate realization. -/
abbrev physicalNormedSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    NormedSpace ℝ (PhysicalL2 g) := by
  letI := physicalNormedAddCommGroup g c hc
  exact (physicalCoordinateEquiv g c hc).addEquiv.normedSpace ℝ

/-- The physical quotient inner product is the genuine coordinate L² inner product. -/
abbrev physicalInnerProductSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    InnerProductSpace ℝ (PhysicalL2 g) := by
  letI := physicalNormedAddCommGroup g c hc
  letI := physicalNormedSpace g c hc
  exact InnerProductSpace.induced ((physicalCoordinateEquiv g c hc).addEquiv.linearEquiv ℝ)

/-- The coordinate realization is an onto real linear isometry of the actual quotient. -/
def physicalCoordinateIsometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    PhysicalL2 g ≃ₗᵢ[ℝ] Lp (CoordinateSpace (E := E)) 2 (volume g) := by
  letI := physicalNormedAddCommGroup g c hc
  letI := physicalNormedSpace g c hc
  exact { (physicalCoordinateEquiv g c hc).addEquiv.linearEquiv ℝ with norm_map' := fun _ => rfl }

/-- The actual physical a.e. quotient is complete. -/
theorem physical_completeSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    CompleteSpace (PhysicalL2 g) := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  exact (physicalCoordinateIsometry g c hc).toIsometryEquiv.completeSpace

/-- All raw L² pairs have an integrable actual physical pairing. -/
theorem integrable_raw_pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a b : RawL2 g) : Integrable (fun x => pair g x (a.section x) (b.section x)) (volume g) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (rawCoordinateLp g c hc a)
    (rawCoordinateLp g c hc b)).congr
  filter_upwards [(raw_coordinates_memLp g c hc a).coeFn_toLp,
    (raw_coordinates_memLp g c hc b).coeFn_toLp] with x ha hb
  change rawCoordinateLp g c hc a x = _ at ha
  change rawCoordinateLp g c hc b x = _ at hb
  rw [ha, hb]
  exact (pair_eq_coordinate_inner g c hc x _ _).symm

/-- The Hilbert inner product is literally the integral of the physical covector pairing. -/
theorem physical_inner_eq_integral (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a b : RawL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    letI := physicalInnerProductSpace g c hc
    ⟪rawClass g a, rawClass g b⟫_ℝ =
      ∫ x, pair g x (a.section x) (b.section x) ∂volume g := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  let := physicalInnerProductSpace g c hc
  change ⟪rawCoordinateLp g c hc a, rawCoordinateLp g c hc b⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(raw_coordinates_memLp g c hc a).coeFn_toLp,
    (raw_coordinates_memLp g c hc b).coeFn_toLp] with x ha hb
  change rawCoordinateLp g c hc a x = _ at ha
  change rawCoordinateLp g c hc b x = _ at hb
  rw [ha, hb]
  exact (pair_eq_coordinate_inner g c hc x _ _).symm


/-- A compact smooth native covector gives its actual measurable finite-mass representative. -/
def rawCore (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) : RawL2 g where
  «section» := coreSection g S
  measurable := (smooth_coreSection g S).continuous.aemeasurable
  finite_mass := integrable_core_pair g S S

omit [T2Space M] [SigmaCompactSpace M] in
/-- Pointwise Young's inequality uses the physical metric, with no coordinate bound. -/
theorem abs_evaluation_le_mass (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (a : Covector (E := E) x) (Y : TangentSpace 𝓘(ℝ, E) x) :
    |a Y| ≤ (pair g x a a + g.inner x Y Y) / 2 := by
  let V := Geometry.Operator.metricSharp g x a.toLinearMap
  have hp := metric_inner_self_nonneg g x (V + Y)
  have hm := metric_inner_self_nonneg g x (V - Y)
  have hv (W : TangentSpace 𝓘(ℝ, E) x) : g.inner x V W = a W :=
    Geometry.Operator.inner_metricSharp g x a.toLinearMap W
  have hsym : g.inner x Y V = a Y := (g.symm x Y V).trans (hv Y)
  simp only [map_add, add_apply, hv, hsym] at hp
  simp only [map_sub, sub_apply, hv, hsym] at hm
  change |a Y| ≤ (a V + g.inner x Y Y) / 2
  rw [abs_le]
  constructor <;> linarith

/-- Evaluation of a raw L² covector on a smooth tangent field is locally integrable. -/
theorem raw_evaluation_locallyIntegrable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : RawL2 g) (Y : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) :
    LocallyIntegrable (fun x => a.section x (Y x)) (volume g) := by
  let : IsLocallyFiniteMeasure (volume g) := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hflat : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (g.inner x (Y x))) :=
    (g.contMDiff.clm_bundle_apply Y.contMDiff).continuous
  have hmetric : Continuous (fun x => g.inner x (Y x) (Y x)) :=
    (continuous_covector_evaluation Y Y.contMDiff.continuous).comp hflat
  have hbound : LocallyIntegrable (fun x =>
      (pair g x (a.section x) (a.section x) + g.inner x (Y x) (Y x)) / 2) (volume g) := by
    convert (a.finite_mass.locallyIntegrable.add hmetric.locallyIntegrable).smul
      (1 / 2 : ℝ) using 1
    funext x
    change (_ + _) / 2 = (1 / 2 : ℝ) * (_ + _)
    ring
  apply hbound.mono (aemeasurable_raw_evaluation g a Y Y.contMDiff.continuous).aestronglyMeasurable
  filter_upwards [] with x
  exact (abs_evaluation_le_mass g x (a.section x) (Y x)).trans (le_abs_self _)


omit [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E]
    [T2Space M] [SigmaCompactSpace M] in
/-- A compactly supported scalar localizes any actual smooth covector section. -/
theorem compactSupport_smul_covector (f : M → ℝ) (hf : HasCompactSupport f)
    (a : Section (E := E) (M := M)) : IsCompact (sectionSupport (f • a)) := by
  apply hf.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  change f x ≠ 0
  intro hzero
  apply hx
  change f x • a x = 0
  rw [hzero, zero_smul]

/-- Physical compact-smooth tests separate every actual measurable finite-mass covector. -/
theorem raw_ae_zero_of_core_pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a : RawL2 g)
    (htest : ∀ S : SmoothCcTensor g 0 1,
      (∫ x, pair g x (coreSection g S x) (a.section x) ∂volume g) = 0) :
    ∀ᵐ x ∂volume g, a.section x = 0 := by
  have heval (Y : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) :
      ∀ᵐ x ∂volume g, a.section x (Y x) = 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, E)
      (raw_evaluation_locallyIntegrable g a Y)
    intro f hf hfc
    let b : Section (E := E) (M := M) := fun x => f x • g.inner x (Y x)
    have hb : Smooth b := hf.smul_section (g.contMDiff.clm_bundle_apply Y.contMDiff)
    have hbc : IsCompact (sectionSupport b) := compactSupport_smul_covector f hfc _
    have h := htest (compactCovectorTensor g b hb hbc)
    rw [coreSection_compactCovectorTensor] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards [] with x
    change f x * a.section x (Y x) =
      f x * g.inner x (Y x) (Geometry.Operator.metricSharp g x (a.section x).toLinearMap)
    rw [Geometry.Operator.inner_metricSharp_right]
    rfl
  have hframe (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      ∀ᵐ x ∂volume g, a.section x (smoothOrthoFrame g (c n) i x) = 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact heval ⟨smoothOrthoFrame g (c n) i, smoothOrthoFrame_smooth g (c n) i⟩
  have hall : ∀ᵐ x ∂volume g, ∀ n i, a.section x (smoothOrthoFrame g (c n) i x) = 0 :=
    (ae_all_iff.mpr fun n => ae_all_iff.mpr (hframe n))
  filter_upwards [hall] with x hx
  apply (fiberCoordinateEquiv g c hc x).injective
  ext i
  exact hx (frameIndex c hc x) i

/-- Compact smooth covectors map linearly to their actual coordinate L² classes. -/
def coreCoordinateMap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    SmoothCcTensor g 0 1 →ₗ[ℝ] Lp (CoordinateSpace (E := E)) 2 (volume g) where
  toFun S := rawCoordinateLp g c hc (rawCore g S)
  map_add' S T := by
    unfold rawCoordinateLp
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [] with x
    change fiberCoordinates g c hc x (coreSection g (S + T) x) = _
    rw [coreSection_add]
    exact map_add (fiberCoordinates g c hc x) _ _
  map_smul' t S := by
    unfold rawCoordinateLp
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [] with x
    change fiberCoordinates g c hc x (coreSection g (t • S) x) = _
    rw [coreSection_smul]
    exact map_smul (fiberCoordinates g c hc x) t _

/-- The compact-core coordinate map preserves the actual mass inner product. -/
theorem coreCoordinateMap_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (S T : SmoothCcTensor g 0 1) :
    ⟪coreCoordinateMap g c hc S, coreCoordinateMap g c hc T⟫_ℝ = ⟪S, T⟫_ℝ := by
  have h := physical_inner_eq_integral g c hc (rawCore g S) (rawCore g T)
  change ⟪coreCoordinateMap g c hc S, coreCoordinateMap g c hc T⟫_ℝ =
    ∫ x, pair g x (coreSection g S x) (coreSection g T x) ∂volume g at h
  rw [h, ← core_inner_eq_integral, UniformSpace.Completion.inner_coe]

/-- Compact-core coordinate realization is an isometry for the native mass seminorm. -/
def coreCoordinateIsometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    SmoothCcTensor g 0 1 →ₗᵢ[ℝ] Lp (CoordinateSpace (E := E)) 2 (volume g) where
  toLinearMap := coreCoordinateMap g c hc
  norm_map' S := by
    have h := coreCoordinateMap_inner g c hc S S
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (coreCoordinateMap g c hc S), norm_nonneg S]


/-- Compact smooth covectors are dense in the genuine measurable coordinate L² space. -/
theorem denseRange_coreCoordinateMap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    DenseRange (coreCoordinateMap g c hc) := by
  change Dense (↑(coreCoordinateMap g c hc).range :
    Set (Lp (CoordinateSpace (E := E)) 2 (volume g)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  change u = 0
  let a := rawOfCoordinates g c hc u (Lp.memLp u)
  have hau : rawCoordinateLp g c hc a = u := (physicalCoordinateEquiv g c hc).right_inv u
  have hz : ∀ᵐ x ∂volume g, a.section x = 0 := by
    apply raw_ae_zero_of_core_pair g c hc a
    intro S
    have h := physical_inner_eq_integral g c hc (rawCore g S) a
    change ⟪coreCoordinateMap g c hc S, rawCoordinateLp g c hc a⟫_ℝ =
      ∫ x, pair g x (coreSection g S x) (a.section x) ∂volume g at h
    rw [hau] at h
    exact h.symm.trans ((Submodule.mem_orthogonal _ u).mp hu _ ⟨S, rfl⟩)
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero (CoordinateSpace (E := E)) 2 (volume g)] with x hx hzero
  rw [hzero]
  have h := congrArg (fiberCoordinates g c hc x) hx
  change fiberCoordinates g c hc x (fiberReconstruct g c hc x (u x)) =
    fiberCoordinates g c hc x 0 at h
  rwa [coordinates_reconstruct, map_zero] at h

/-- The native L² completion is realized isometrically by actual coordinate functions. -/
def l2CoordinateIsometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    TensorL2 0 1 g →ₗᵢ[ℝ] Lp (CoordinateSpace (E := E)) 2 (volume g) :=
  (coreCoordinateIsometry g c hc).fromCompletion

/-- The completed realization agrees with every original compact smooth covector. -/
theorem l2CoordinateIsometry_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (S : SmoothCcTensor g 0 1) :
    l2CoordinateIsometry g c hc (S : TensorL2 0 1 g) = coreCoordinateMap g c hc S :=
  LinearIsometry.fromCompletion_apply_coe (coreCoordinateIsometry g c hc) S

/-- Completeness and actual compact-core density make the native realization onto. -/
theorem l2CoordinateIsometry_surjective (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    Function.Surjective (l2CoordinateIsometry g c hc) := by
  have hd : DenseRange (l2CoordinateIsometry g c hc) :=
    (denseRange_coreCoordinateMap g c hc).mono (by
      rintro _ ⟨S, rfl⟩
      exact ⟨(S : TensorL2 0 1 g), l2CoordinateIsometry_core g c hc S⟩)
  intro u
  have h := hd u
  rwa [(l2CoordinateIsometry g c hc).isometry.isClosedEmbedding.isClosed_range.closure_eq] at h

/-- Onto canonical realization of the native L² completion in the actual a.e. quotient. -/
def physicalRealization (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    TensorL2 0 1 g ≃ₗᵢ[ℝ] PhysicalL2 g := by
  letI := physicalNormedAddCommGroup g c hc
  letI := physicalNormedSpace g c hc
  exact (LinearIsometryEquiv.ofSurjective (l2CoordinateIsometry g c hc)
    (l2CoordinateIsometry_surjective g c hc)).trans (physicalCoordinateIsometry g c hc).symm


/-- The onto physical realization agrees with every actual compact smooth representative. -/
theorem physicalRealization_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (S : SmoothCcTensor g 0 1) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    physicalRealization g c hc (S : TensorL2 0 1 g) = rawClass g (rawCore g S) := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  apply (physicalCoordinateIsometry g c hc).injective
  change (physicalCoordinateIsometry g c hc)
    ((physicalCoordinateIsometry g c hc).symm
      (l2CoordinateIsometry g c hc (S : TensorL2 0 1 g))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, l2CoordinateIsometry_core]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
/-- Canonical J acts continuously on the original full cotangent total space. -/
theorem continuous_jstar_total :
    Continuous (fun z : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) =>
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := Covector (E := E) (M := M)) z.1
        (z.2.comp (ComplexManifold.canonicalRealTangentJ z.1))) := by
  let D := (𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ)
  have hi : ContMDiff D D ∞
      (id : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) → _) := contMDiff_id
  have hp : ContMDiff D 𝓘(ℝ, E) ∞
      (fun z : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) => z.1) :=
    contMDiff_proj (Covector (E := E) (M := M))
  have hJ := (ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun.comp hp
  exact (hi.clm_bundle_comp hJ).continuous

/-- The actual pointwise J action preserves measurable finite physical mass. -/
def rawJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalKahler.Hermitian g)
    (a : RawL2 g) : RawL2 g where
  «section» := jstar a.section
  measurable := by
    let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M))) := borel _
    let q : TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) →
        TotalSpace (E →L[ℝ] ℝ) (Covector (E := E) (M := M)) :=
      fun z => TotalSpace.mk' (E →L[ℝ] ℝ) z.1
        (z.2.comp (ComplexManifold.canonicalRealTangentJ z.1))
    have hq : Measurable q := continuous_jstar_total.measurable
    exact Measurable.comp_aemeasurable (g := q) hq a.measurable
  finite_mass := by
    convert a.finite_mass using 1
    funext x
    exact pair_jstar g hg x _ _

/-- The constructed quotient addition is literal pointwise addition of physical representatives. -/
theorem physical_add_representative (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a b : RawL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    ∃ d : RawL2 g, d.section = a.section + b.section ∧
      rawClass g d = rawClass g a + rawClass g b := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  let u := fun x => fiberCoordinates g c hc x (a.section x)
  let v := fun x => fiberCoordinates g c hc x (b.section x)
  have hu : MemLp u 2 (volume g) := raw_coordinates_memLp g c hc a
  have hv : MemLp v 2 (volume g) := raw_coordinates_memLp g c hc b
  let d := rawOfCoordinates g c hc (u + v) (hu.add hv)
  have hd : d.section = a.section + b.section := by
    funext x
    apply (fiberCoordinateEquiv g c hc x).injective
    change fiberCoordinates g c hc x (fiberReconstruct g c hc x ((u + v) x)) = _
    rw [coordinates_reconstruct]
    exact (map_add (fiberCoordinates g c hc x) (a.section x) (b.section x)).symm
  refine ⟨d, hd, ?_⟩
  apply (physicalCoordinateIsometry g c hc).injective
  rw [map_add]
  change rawCoordinateLp g c hc d = rawCoordinateLp g c hc a + rawCoordinateLp g c hc b
  unfold rawCoordinateLp
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  filter_upwards [] with x
  rw [hd]
  exact map_add (fiberCoordinates g c hc x) _ _

/-- The constructed quotient scalar multiplication is literal multiplication of representatives. -/
theorem physical_smul_representative (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (t : ℝ) (a : RawL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    ∃ b : RawL2 g, b.section = t • a.section ∧ rawClass g b = t • rawClass g a := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  let u := fun x => fiberCoordinates g c hc x (a.section x)
  have hu : MemLp u 2 (volume g) := raw_coordinates_memLp g c hc a
  let b := rawOfCoordinates g c hc (t • u) (hu.const_smul t)
  have hb : b.section = t • a.section := by
    funext x
    apply (fiberCoordinateEquiv g c hc x).injective
    change fiberCoordinates g c hc x (fiberReconstruct g c hc x ((t • u) x)) = _
    rw [coordinates_reconstruct]
    exact (map_smul (fiberCoordinates g c hc x) t (a.section x)).symm
  refine ⟨b, hb, ?_⟩
  apply (physicalCoordinateIsometry g c hc).injective
  rw [map_smul]
  change rawCoordinateLp g c hc b = t • rawCoordinateLp g c hc a
  unfold rawCoordinateLp
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards [] with x
  rw [hb]
  exact map_smul (fiberCoordinates g c hc x) t _

/-- The zero class has the actual identically zero covector representative. -/
theorem physical_zero_representative (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    ∃ a : RawL2 g, a.section = 0 ∧ rawClass g a = 0 := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  refine ⟨rawCore g 0, ?_, ?_⟩
  · funext x
    rfl
  · rw [← physicalRealization_core]
    change physicalRealization g c hc (0 : TensorL2 0 1 g) = 0
    exact map_zero _


/-- The quotient action is the conjugate of the actual native canonical-J action. -/
def physicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalKahler.Hermitian g)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    PhysicalL2 g ≃ₗᵢ[ℝ] PhysicalL2 g := by
  letI := physicalNormedAddCommGroup g c hc
  letI := physicalNormedSpace g c hc
  exact (physicalRealization g c hc).symm.trans
    ((l2JEquiv g hg).trans (physicalRealization g c hc))

/-- The actual quotient and native completion actions commute with realization. -/
theorem physicalJ_realization (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (v : TensorL2 0 1 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    physicalJ g hg c hc (physicalRealization g c hc v) =
      physicalRealization g c hc (l2JEquiv g hg v) := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  change physicalRealization g c hc (l2JEquiv g hg
    ((physicalRealization g c hc).symm (physicalRealization g c hc v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The quotient J action squares to minus identity on every actual measurable class. -/
theorem physicalJ_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (q : PhysicalL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    physicalJ g hg c hc (physicalJ g hg c hc q) = -q := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  obtain ⟨v, rfl⟩ := (physicalRealization g c hc).surjective q
  rw [physicalJ_realization, physicalJ_realization]
  change physicalRealization g c hc (l2J g hg (l2J g hg v)) = _
  rw [l2J_sq, map_neg]

/-- The inverse quotient action is minus the same canonical action. -/
theorem physicalJ_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (q : PhysicalL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    (physicalJ g hg c hc).symm q = -physicalJ g hg c hc q := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  apply (physicalJ g hg c hc).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_neg, physicalJ_sq, neg_neg]

/-- The actual compact smooth representatives are dense in the physical quotient. -/
theorem denseRange_physical_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    DenseRange (fun S : SmoothCcTensor g 0 1 =>
      physicalRealization g c hc (S : TensorL2 0 1 g)) := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  exact (physicalRealization g c hc).surjective.denseRange.comp
    UniformSpace.Completion.denseRange_coe (physicalRealization g c hc).continuous

omit [T2Space M] [SigmaCompactSpace M] in
/-- The physical metric makes precomposition by J skew-adjoint. -/
theorem pair_right_jstar (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (x : M) (a b : Covector (E := E) x) :
    pair g x a (b.comp (ComplexManifold.canonicalRealTangentJ x)) =
      -pair g x (a.comp (ComplexManifold.canonicalRealTangentJ x)) b := by
  unfold pair
  rw [metricSharp_jstar g hg, map_neg]
  rfl

/-- The quotient action is literally pointwise precomposition by canonical J on every raw input. -/
theorem physicalJ_raw (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a : RawL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    physicalJ g hg c hc (rawClass g a) = rawClass g (rawJ g hg a) := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  let := physicalInnerProductSpace g c hc
  apply ext_inner_left ℝ
  intro v
  have he : (fun v => ⟪v, physicalJ g hg c hc (rawClass g a)⟫_ℝ) =
      (fun v => ⟪v, rawClass g (rawJ g hg a)⟫_ℝ) := by
    apply (denseRange_physical_core g c hc).equalizer
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext S
    change ⟪physicalRealization g c hc (S : TensorL2 0 1 g),
      physicalJ g hg c hc (rawClass g a)⟫_ℝ =
      ⟪physicalRealization g c hc (S : TensorL2 0 1 g), rawClass g (rawJ g hg a)⟫_ℝ
    have hflip := (physicalJ g hg c hc).symm.inner_map_eq_flip
      (physicalRealization g c hc (S : TensorL2 0 1 g)) (rawClass g a)
    change ⟪(physicalJ g hg c hc).symm (physicalRealization g c hc
      (S : TensorL2 0 1 g)), rawClass g a⟫_ℝ =
      ⟪physicalRealization g c hc (S : TensorL2 0 1 g),
        physicalJ g hg c hc (rawClass g a)⟫_ℝ at hflip
    have hcore : l2JEquiv g hg (S : TensorL2 0 1 g) = (coreJ g S : TensorL2 0 1 g) :=
      l2J_core g hg S
    rw [← hflip, physicalJ_symm, inner_neg_left, physicalJ_realization, hcore,
      physicalRealization_core, physicalRealization_core,
      physical_inner_eq_integral, physical_inner_eq_integral, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with x
    change -pair g x (coreSection g (coreJ g S) x) (a.section x) =
      pair g x (coreSection g S x) (jstar a.section x)
    rw [coreSection_coreJ]
    exact (pair_right_jstar g hg x _ _).symm
  exact congrFun he v


/-- The actual minimal H¹ range is invariant in both directions under the physical J action. -/
theorem physicalJ_minimal_range (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (q : PhysicalL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    q ∈ range (fun a => physicalRealization g c hc (TensorH1ComplToTensorL2 g 0 1 a)) ↔
      physicalJ g hg.1 c hc q ∈ range
        (fun a => physicalRealization g c hc (TensorH1ComplToTensorL2 g 0 1 a)) := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  have hforward (p : PhysicalL2 g)
      (hp : p ∈ range (fun a => physicalRealization g c hc (TensorH1ComplToTensorL2 g 0 1 a))) :
      physicalJ g hg.1 c hc p ∈ range
        (fun a => physicalRealization g c hc (TensorH1ComplToTensorL2 g 0 1 a)) := by
    obtain ⟨a, rfl⟩ := hp
    refine ⟨h1JEquiv g hg a, ?_⟩
    change physicalRealization g c hc
      (TensorH1ComplToTensorL2 g 0 1 (h1JEquiv g hg a)) =
      physicalJ g hg.1 c hc (physicalRealization g c hc (TensorH1ComplToTensorL2 g 0 1 a))
    rw [h1J_l2, physicalJ_realization]
  refine ⟨hforward q, ?_⟩
  intro hq
  obtain ⟨a, ha⟩ := hforward _ hq
  refine ⟨-a, ?_⟩
  change physicalRealization g c hc (TensorH1ComplToTensorL2 g 0 1 (-a)) = q
  change physicalRealization g c hc (TensorH1ComplToTensorL2 g 0 1 a) = _ at ha
  rw [map_neg, map_neg, ha, physicalJ_sq, neg_neg]

/-- Every actual measurable class has a sequence from the existing compact smooth core. -/
theorem physical_exists_core_sequence (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n))
    (a : RawL2 g) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    ∃ S : ℕ → SmoothCcTensor g 0 1,
      Tendsto (fun n => physicalRealization g c hc (S n : TensorL2 0 1 g))
        atTop (𝓝 (rawClass g a)) := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_physical_core g c hc (rawClass g a))
  choose S hS using hv
  refine ⟨S, ?_⟩
  convert ht using 1
  funext n
  exact hS n

/-- Actual compact-core values uniquely determine the onto physical realization. -/
theorem physicalRealization_unique (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) :
    letI := physicalNormedAddCommGroup g c hc
    letI := physicalNormedSpace g c hc
    ∀ R' : TensorL2 0 1 g ≃ₗᵢ[ℝ] PhysicalL2 g,
      (∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
        a.section = coreSection g S ∧ R' (S : TensorL2 0 1 g) = rawClass g a) →
      R' = physicalRealization g c hc := by
  let := physicalNormedAddCommGroup g c hc
  let := physicalNormedSpace g c hc
  intro R' hR'
  ext v
  apply congrFun (UniformSpace.Completion.denseRange_coe.equalizer R'.continuous
    (physicalRealization g c hc).continuous _) v
  funext S
  change R' (S : TensorL2 0 1 g) = physicalRealization g c hc (S : TensorL2 0 1 g)
  obtain ⟨a, ha, hRa⟩ := hR' S
  rw [hRa, physicalRealization_core]
  exact Quotient.sound (Filter.Eventually.of_forall fun x => congrFun ha x)

/-- The complete actual quotient, Hilbert realization and pointwise action laws on nonempty M. -/
theorem physicalQuotientLaws_nonempty [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    PhysicalQuotientLaws g (l2JEquiv g hg.1) := by
  obtain ⟨c, hc⟩ := exists_frame_centers (E := E) (M := M)
  refine ⟨physicalNormedAddCommGroup g c hc, physicalNormedSpace g c hc,
    physicalInnerProductSpace g c hc, physicalRealization g c hc, physicalJ g hg.1 c hc,
    physical_completeSpace g c hc, integrable_raw_pair g c hc, physical_inner_eq_integral g c hc,
    physical_add_representative g c hc, physical_smul_representative g c hc,
    physical_zero_representative g c hc, ?_, ?_, ?_, physicalJ_sq g hg.1 c hc,
    physicalJ_symm g hg.1 c hc, physicalJ_minimal_range g hg c hc,
    physical_exists_core_sequence g c hc, physicalRealization_unique g c hc⟩
  · intro S
    exact ⟨rawCore g S, rfl, physicalRealization_core g c hc S⟩
  · intro a
    exact ⟨rawJ g hg.1 a, rfl, physicalJ_raw g hg.1 c hc a⟩
  · intro v
    exact (physicalJ_realization g hg.1 c hc v).symm


omit [T2Space M] [SigmaCompactSpace M] in
/-- On an empty original manifold every compact covector core is zero. -/
theorem core_eq_zero_of_isEmpty [IsEmpty M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : SmoothCcTensor g 0 1) : S = 0 := by
  apply coreSection_injective g
  funext x
  exact isEmptyElim x

/-- On an empty original manifold the native L² completion is zero. -/
theorem l2_eq_zero_of_isEmpty [IsEmpty M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : TensorL2 0 1 g) : a = 0 := by
  induction a using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq continuous_id continuous_const
  | ih S => rw [core_eq_zero_of_isEmpty g S, UniformSpace.Completion.coe_zero]

/-- On an empty original manifold the native H¹ completion is zero. -/
theorem h1_eq_zero_of_isEmpty [IsEmpty M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (a : TensorH1Compl g 0 1) : a = 0 := by
  induction a using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq continuous_id continuous_const
  | ih S =>
    have hS : S = 0 := SmoothCcTensorH1.ext (core_eq_zero_of_isEmpty g S.toCcTensor)
    rw [hS, UniformSpace.Completion.coe_zero]

/-- The actual a.e. quotient is a singleton on an empty original manifold. -/
theorem physical_subsingleton_of_isEmpty [IsEmpty M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Subsingleton (PhysicalL2 g) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b ?_⟩
  intro a b
  exact Quotient.sound (Filter.Eventually.of_forall fun x => isEmptyElim x)

/-- The full physical quotient contract retains the empty-manifold case. -/
theorem physicalQuotientLaws_empty [IsEmpty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    PhysicalQuotientLaws g (l2JEquiv g hg.1) := by
  let : Subsingleton (PhysicalL2 g) := physical_subsingleton_of_isEmpty g
  let : Unique (PhysicalL2 g) := ⟨⟨rawClass g (rawCore g 0)⟩, fun _ => Subsingleton.elim _ _⟩
  let : Unique (TensorL2 0 1 g) := ⟨⟨0⟩, l2_eq_zero_of_isEmpty g⟩
  let e := Equiv.ofUnique (PhysicalL2 g) (TensorL2 0 1 g)
  let qN := e.normedAddCommGroup
  let := qN
  let qS : NormedSpace ℝ (PhysicalL2 g) := e.addEquiv.normedSpace ℝ
  let := qS
  let qI : InnerProductSpace ℝ (PhysicalL2 g) :=
    InnerProductSpace.induced (e.addEquiv.linearEquiv ℝ)
  let := qI
  let R₀ : PhysicalL2 g ≃ₗᵢ[ℝ] TensorL2 0 1 g :=
    { e.addEquiv.linearEquiv ℝ with norm_map' := fun _ => rfl }
  refine ⟨qN, qS, qI, R₀.symm, LinearIsometryEquiv.refl ℝ _,
    R₀.toIsometryEquiv.completeSpace, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    convert (integrable_zero M ℝ (volume g)) using 1
  · intro a b
    rw [Subsingleton.elim (rawClass g a) 0, inner_zero_left]
    symm
    exact integral_of_isEmpty
  · intro a b
    exact ⟨rawCore g 0, funext (fun x => isEmptyElim x), Subsingleton.elim _ _⟩
  · intro t a
    exact ⟨rawCore g 0, funext (fun x => isEmptyElim x), Subsingleton.elim _ _⟩
  · exact ⟨rawCore g 0, funext (fun x => isEmptyElim x), Subsingleton.elim _ _⟩
  · intro S
    exact ⟨rawCore g S, rfl, Subsingleton.elim _ _⟩
  · intro a
    exact ⟨rawJ g hg.1 a, rfl, Subsingleton.elim _ _⟩
  · intro v
    exact Subsingleton.elim _ _
  · intro q
    exact Subsingleton.elim _ _
  · intro q
    exact Subsingleton.elim _ _
  · intro q
    constructor <;> intro _ <;> exact ⟨0, Subsingleton.elim _ _⟩
  · intro a
    refine ⟨fun _ => 0, ?_⟩
    convert tendsto_const_nhds (x := rawClass g a) using 1
  · intro R' _
    ext v
    exact Subsingleton.elim _ _

/-- Complete physical quotient realization and canonical action without a nonempty assumption. -/
theorem physicalQuotientLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    PhysicalQuotientLaws g (l2JEquiv g hg.1) := by
  cases isEmpty_or_nonempty M with
  | inl h => exact physicalQuotientLaws_empty g hg
  | inr h => exact physicalQuotientLaws_nonempty g hg

/-- The whole approved native geometric family, with actual quotient and the same native actions. -/
theorem nativeContract : NativeContract (E := E) (M := M) := by
  intro g hg
  exact ⟨fiberContract g hg, ricciIntegralContract g hg, coreJ g,
    l2JEquiv g hg.1, h1JEquiv g hg, coreLaws g, completionLaws g hg,
    physicalQuotientLaws g hg⟩

/-- The native geometric producer retains every original manifold and all degenerate cases. -/
theorem geometricFamily : GeometricFamily.{uE,uM} := by
  intro E _ _ _ M _ _ _ _ _
  exact nativeContract

end Core

end DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ

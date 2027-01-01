/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianTensorMetric
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import DifferentialGeometry.Tensor.Exterior.Descent
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! SOURCE candidates only: no elaboration or target-proof acceptance is claimed. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

namespace HermitianCurvatureGeometry
universe uE uM uF uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
omit [FiniteDimensional ℂ E] in
/-- Scalar restriction agrees with the original compatible real scalar structure. -/
theorem compatibleRealIsManifold : IsManifold 𝓘(ℝ, E) ∞ M := by
  have h : letI := NormedSpace.restrictScalars ℝ ℂ E
      IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  rw [heq] at h
  exact h

/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := compatibleRealIsManifold

omit [FiniteDimensional ℂ E] in
/-- The actual canonical dC, transported along equality of real scalar structures. -/
def compatibleDC (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : DifferentialForm 𝓘(ℝ, E) M 1 := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  exact ComplexManifold.canonicalDC φ

omit [FiniteDimensional ℂ E] in
/-- The transport retains the literal canonical dC evaluation and normalization. -/
theorem compatibleDC_apply (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    compatibleDC φ x ![v] = -mvfderiv 𝓘(ℝ, E) φ x (canonicalRealTangentJ x v) / 2 := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  exact ComplexManifold.canonicalDC_apply φ x v

/-- Literal pairwise J-invariance, not just the diagonal evaluation. -/
def Real11 (R : DifferentialForm 𝓘(ℝ, E) M 2) : Prop :=
  ∀ x (v w : TangentSpace 𝓘(ℝ, E) x),
    R x ![canonicalRealTangentJ x v, canonicalRealTangentJ x w] = R x ![v,w]

section NativeRankOne
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- The actual positive smooth native metric; no reconstructed fibre norm. -/
abbrev Metric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V

/-- Hermitian law on the native real metric. -/
def Hermitian (h : Metric (E := E) (F := F) (V := V)) : Prop :=
  ∀ x v w, h.inner x (Complex.I • v) (Complex.I • w) = h.inner x v w

/-- Local pulled-back frames are dependent sections s(z) ∈ V(a(z)).
They need not descend through a, and a need not be injective or globally holomorphic. -/
def FrameLaw (h : Metric (E := E) (F := F) (V := V))
    (R : DifferentialForm 𝓘(ℝ, E) M 2) : Prop :=
  ∀ (n : ℕ) (U : Set (Model n)), IsOpen U →
    ∀ (a : Model n → M), ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, E) ∞ a U →
    ∀ (s : ∀ z, V (a z)),
      ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
        (fun z => TotalSpace.mk' F (a z) (s z)) U →
      (∀ z ∈ U, s z ≠ 0) →
      ∀ z ∈ U, (R (a z)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, E) a z) =
        ddC (fun y => -Real.log (h.inner (a y) (s y) (s y))) z

/-- All canonical curvature outputs. The defining frame law is an output, not input. -/
def CurvatureLaw (h : Metric (E := E) (F := F) (V := V))
    (R : DifferentialForm 𝓘(ℝ, E) M 2) : Prop :=
  FrameLaw h R ∧ DifferentialForm.exteriorDerivative R = 0 ∧ Real11 R
end NativeRankOne
end HermitianCurvatureGeometry

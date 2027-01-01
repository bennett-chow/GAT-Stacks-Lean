/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Context.NativeSpaces
import RicciFlow.Analysis.Parabolic.MovingMass.Context.CompactCoefficients

/-! SOURCE only: complete statements and unelaborated proof candidates. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- Literal frozen parent body. -/
def CovectorMassContract
    [BoundarylessManifold I M] : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ (Ω : Set M), IsOpen Ω → IsCompact (closure Ω) →
  ∀ u v : CovectorField I M, CompactSmoothCovector u → CompactSmoothCovector v →
    covectorSupport u ⊆ Ω → covectorSupport v ⊆ Ω →
  ∀ r ∈ D.regular,
    HasDerivAt (fun t => covectorMass S Ω t u v) (covectorMassDot S Ω r u v) r
/-- Literal frozen parent body. -/
def VectorMassContract
    [BoundarylessManifold I M] : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ Ω : Set M, IsOpen Ω → IsCompact (closure Ω) →
  ∀ v w : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    HasCompactSupport (v : VectorField I M) → HasCompactSupport (w : VectorField I M) →
    tsupport (v : VectorField I M) ⊆ Ω → tsupport (w : VectorField I M) ⊆ Ω →
  ∀ c τ, c - τ ∈ D.regular →
    HasDerivAt (fun q => reversedVectorMass S Ω c q v w)
      (reversedVectorMassDot S Ω c τ v w) τ
/-- Literal frozen parent body. -/
def CompactMetricContract : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ D.regular →
  ∀ K : Set M, IsCompact K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      C⁻¹ * (S.base.metric a).inner x v v ≤ (S.base.metric t).inner x v v ∧
      (S.base.metric t).inner x v v ≤ C * (S.base.metric a).inner x v v
/-- Literal frozen parent body. -/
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
/-- Four literal conclusions; original physical domains and hypotheses are retained. -/
def OriginalFamily [I.Boundaryless] : Prop :=
  CovectorMassContract (I := I) (M := M) (D := D) ∧
  VectorMassContract (I := I) (M := M) (D := D) ∧
  CompactMetricContract (I := I) (M := M) (D := D) ∧
  CovectorMassMultiplierContract (I := I) (M := M) (D := D)

end Pro.MovingMass

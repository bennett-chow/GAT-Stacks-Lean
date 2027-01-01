/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothingTraceInputs
import RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral

/-! # Signed curvature error in the actual smoothing metric -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent

/-- A nonnegative real quadratic form is bounded by its full trace.
The endomorphism need not be self-adjoint. -/
def QuadraticTrace (g : SmoothRiemannianMetric I G) : Prop :=
  ∀ x (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x),
    (∀ v, 0 ≤ g.inner x (T v) v) →
    0 ≤ LinearMap.trace ℝ _ T ∧
    ∀ v, g.inner x (T v) v ≤ LinearMap.trace ℝ _ T * g.inner x v v

/-- Scalar error at one node. The factor two converts the complex trace
to the real trace. The second correction handles both discrepancy signs. -/
def smoothingLoss {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I G)
    (H : Form E G 2) (R : ι → Form E G 2) (a : ι → ℝ) (z : ι → G → ℝ) (x : G) : ℝ :=
  ∑ i, |a i| * (realTrace g (R i) x + 2 * z i x * realTrace g H x)

/-- Pointwise and integral control for a finite family, with z the
curvature bound times the corresponding section weight. -/
def SignedLoss {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I G)
    (H : Form E G 2) (R : ι → Form E G 2) (a : ι → ℝ) (z : ι → G → ℝ) : Prop :=
  (∀ x v, 0 ≤ H x ![v, canonicalRealTangentJ x v]) →
  (∀ i x, 0 ≤ z i x) →
  (∀ i x v, -(z i x * H x ![v, canonicalRealTangentJ x v]) ≤
    R i x ![v, canonicalRealTangentJ x v]) →
  (∀ x, 0 ≤ smoothingLoss g H R a z x) ∧
  (∀ x v, |∑ i, a i * R i x ![v, canonicalRealTangentJ x v]| ≤
    smoothingLoss g H R a z x * g.inner x v v) ∧
  ((∀ i, Integrable (realTrace g (R i)) (vol g)) →
    (∀ i, Integrable (fun x => z i x * realTrace g H x) (vol g)) →
    Integrable (smoothingLoss g H R a z) (vol g) ∧
    (∫ x, smoothingLoss g H R a z x ∂vol g) =
      ∑ i, |a i| * ((∫ x, realTrace g (R i) x ∂vol g) +
        2 * ∫ x, z i x * realTrace g H x ∂vol g))

end MMPCheck.Projective
end

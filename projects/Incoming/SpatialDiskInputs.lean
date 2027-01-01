/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClassBounds
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
import RicciFlow.Analysis.Elliptic.MeanRegistration
import RicciFlow.Analysis.Elliptic.DiskHessian
import RicciFlow.Analysis.Elliptic.AffineDiskForm
import RicciFlow.Analysis.Elliptic.JetResolution

/-! # Intrinsic disk tests for the smoothed steps -/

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
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℝ, ℂ)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


local notation "Sc" => C^∞⟮I, G; ℝ⟯

open MeasureTheory.RegularMassChart
variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The local holomorphicity is required only in the open unit disk.
The actual derivative at a critical point is allowed to vanish. -/
def SpatialDiskLevi (γ : ℂ → G) (u : Sc) : Prop :=
  ContMDiff IC I ∞ γ →
  (∀ z : ℂ, ‖z‖ < 1 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) γ z) →
  ∀ z : ℂ, ‖z‖ < 1 →
    let v := mfderiv IC I γ z (1 : ℂ)
    2 * Complex.diskLevi (u ∘ γ) z = localDdc u (γ z) v (J (γ z) v)

/-- A lifted regular test. The two functions can be smooth extensions
of local primitives. Only the quadratic evaluations along the disk
are used. The scale is bounded by the mean excess of a fixed form. -/
def LiftedSpatialTest (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (d : Real.LeviMean S) : Prop :=
  ∃ (ν : Measure Circle) (γ : ℂ → Ω) (a r : Sc),
    let γ₀ := (Subtype.val : Ω → G) ∘ γ
    IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧
    ContMDiff IC I ∞ γ₀ ∧ Continuous γ ∧
    (∀ z : ℂ, ‖z‖ < 1 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) γ₀ z) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → C.inclusion (γ z) ∈ d.carrier) ∧
    d.IsBoundaryTest ν (C.inclusion ∘ γ) (a ∘ γ₀) ∧
    d.scale ≤ (∫ i : Circle, r (γ₀ i) ∂ν) - r (γ₀ 0) ∧
    ∀ z : ℂ, ‖z‖ < 1 → ∀ v : E,
      localDdc a (γ₀ z) v (J (γ₀ z) v) = A (γ₀ z) ![v, J (γ₀ z) v] ∧
      localDdc r (γ₀ z) v (J (γ₀ z) v) = R (γ₀ z) ![v, J (γ₀ z) v]

/-- A directional comparison on the lifted carrier suffices for the
corrected boundary test. No global continuity of the extension V. -/
def SpatialDiskMean (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (d : Real.LeviMean S) (V : S → ℝ) (u : Sc) (c : ℝ) : Prop :=
  Topology.IsInducing C.inclusion → LiftedSpatialTest Ω C A R d →
  d.carrier ⊆ range C.inclusion → (∀ x : Ω, V (C.inclusion x) = u x.val) →
  0 ≤ c → (∀ x : Ω, C.inclusion x ∈ d.carrier → ∀ v : E,
    c * R x.val ![v,J x.val v] ≤
      A x.val ![v,J x.val v] + localDdc u x.val v (J x.val v)) →
  ContinuousOn V d.carrier ∧
    V d.center + c * d.scale ≤ (∫ y, V y ∂d.μ) + d.background

/-- Only an eventual lower metric bound is needed on the fixed
smaller patch. The same positive margin works before choosing the disk,
the tolerance or the approximation index. -/
def SpatialDiskPatches (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (L : Λ → Real.LeviMean S)
    (K : Ω → Set (κ → ℂ)) (h : SmoothRiemannianMetric I G)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u : ℕ → Sc) (V : ℕ → S → ℝ) : Prop :=
  Topology.IsInducing C.inclusion → CanonicalKahlerPotential.IsKahler h →
  IsClosedReal11 R → Tendsto δ atTop (𝓝 0) →
  (∀ j, CanonicalKahler.Hermitian (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    A + δ j • canonicalFundamentalForm h + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, ∀ x : Ω, V j (C.inclusion x) = u j x.val) →
  (∀ x i, (L i).carrier ⊆ (C.inclusion ∘ C.chart x) '' K x →
    LiftedSpatialTest Ω C A R (L i)) →
  (∀ x, ∃ l : ℝ, 0 < l ∧ ∀ᶠ j in atTop, ∀ y ∈ C.chart x '' K x, ∀ v : E,
    l * h.inner y.val v v ≤ (g j).inner y.val v v) →
  C.HasPatchMargins L K V


end MMPCheck.Projective
end

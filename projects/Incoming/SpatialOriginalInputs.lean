/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAnalyticInputs
import SpatialPhysicalInputs

/-! # Realize interior gain on the original regular mass chart -/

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
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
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


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [CompactSpace S]

open MeasureTheory.RegularMassChart

/-- A closed triple ball maps inside any prescribed neighborhood in
the original open set. No extension of the regular chart is needed. -/
def SpatialRegularBall (Ω : TopologicalSpace.Opens G) (x : Ω) (Z : Set Ω) : Prop :=
  let c := chartAt E x.val
  Z ∈ 𝓝 x → ∃ s : ℝ, 0 < s ∧ closure (Metric.ball (c x.val) (3 * s)) ⊆
    c.target ∩ c.symm ⁻¹' (Subtype.val '' Z)

/-- All orders for the genuine regularized solutions at the given
step. The limit uses the same centered charts as the mass model. -/
def SpatialOriginalGain (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (s t : ℝ) (v : S → ℝ) (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) : Prop :=
  CenteredChart C A e → s < t → IsClosedReal11 (P + t • Y) →
  CanonicalKahlerPotential.IsKahler h → (∀ i y, 0 ≤ D i y) →
  (∀ x : Ω, ∀ i, 0 < D i x.val) → SpatialInteriorGain Ω C h P Y D a q s t v


end MMPCheck.Projective
end

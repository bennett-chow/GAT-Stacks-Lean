/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCorrectionInputs
import SmoothingSchwarz
import QuadraticTrace
import ScalarKahler

/-! # Corrected Schwarz estimate and the interior metric lower bound -/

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

variable {ι : Type*} [Fintype ι]

/-- A compact reference lower bound after adding a pole of the
actual new class. This is stronger than ComparisonPoles alone. -/
def SpatialStrictPole (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (A : Form E G 2) : Prop :=
  ∃ (ℓ : C^∞⟮I, Ω; ℝ⟯) (c : ℝ), 0 < c ∧ (∀ x, ℓ x ≤ 0) ∧
    (∀ z, IsCompact {x | z ≤ ℓ x}) ∧
    ∀ x : Ω, ∀ v : E,
      c * h.inner x.val v v ≤ A x.val ![v,J x.val v] + localDdc ℓ x v (J x v)

/-- Convert the tensor correction into its scalar Laplacian. Both
traces are taken in g and the energy uses half of the real trace. -/
def SpatialSchwarz (h g : SmoothRiemannianMetric I G) (p : Sc) (l B k : ℝ) : Prop :=
  CanonicalKahlerPotential.IsKahler h → CanonicalKahlerPotential.IsKahler g →
  0 ≤ k → TargetCurvatureBound h k → 0 ≤ l →
  (∀ x v, let H := B * h.inner x v v + localDdc p x v (J x v)
    0 ≤ H ∧ -(l * g.inner x v v) - H ≤ ricciTensorBilin g x v v) →
  let S := energy g h id
  let F := fun x => Real.log (1 + S x) + 2 * p x
  ContMDiff I 𝓘(ℝ) ∞ F ∧
    ∀ x, -(2 * l) - 4 * (B + k) * S x ≤ laplacian (LeviCivita g) g F x

/-- A contact on the regular open controls the compact trace at
that point. No maximum principle across a deleted set is required. -/
def SpatialContact (Ω : TopologicalSpace.Opens G) (h g : SmoothRiemannianMetric I G)
    (A : Form E G 2) (u : Sc) (ℓ : C^∞⟮I, Ω; ℝ⟯)
    (F : G → ℝ) (δ K c b D : ℝ) : Prop :=
  CanonicalKahlerPotential.IsKahler h → CanonicalKahlerPotential.IsKahler g →
  canonicalFundamentalForm g = A + δ • canonicalFundamentalForm h + manifoldDdc J u u.contMDiff →
  0 ≤ δ → 0 ≤ K → 2 * K * c = b + 1 →
  ContMDiff I 𝓘(ℝ) ∞ F →
  ∀ x : Ω, (∀ v : E, c * h.inner x.val v v ≤
    A x.val ![v,J x.val v] + localDdc ℓ x v (J x v)) →
  -D - b * energy g h id x.val ≤ laplacian (LeviCivita g) g F x.val →
  IsLocalMax (fun y : Ω => F y.val + K * (ℓ y - u y.val)) x →
  energy g h id x.val ≤ D + K * Module.finrank ℝ E

/-- The estimate is uniform in the smoothing index, locally on the
regular locus. The step length can enter the constant. -/
def SpatialMetricFloor (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G) (A : Form E G 2) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (u p : ℕ → Sc) (l B M N : ℝ) : Prop :=
  CanonicalKahlerPotential.IsKahler h → SpatialStrictPole Ω h A →
  0 ≤ l → 0 ≤ B → (∀ j, 0 ≤ δ j) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    A + δ j • canonicalFundamentalForm h + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j x, |u j x| ≤ N) → (∀ j x, p j x ≤ M) →
  (∀ x : Ω, ∃ Z ∈ 𝓝 x, ∃ m : ℝ, ∀ j, ∀ y ∈ Z, m ≤ p j y.val) →
  (∀ j x v, let H := B * h.inner x v v + localDdc (p j) x v (J x v)
    0 ≤ H ∧ -(l * (g j).inner x v v) - H ≤ ricciTensorBilin (g j) x v v) →
  ∀ x : Ω, ∃ Z ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∀ j, ∀ y ∈ Z, ∀ v : E,
    c * h.inner y.val v v ≤ (g j).inner y.val v v


end MMPCheck.Projective
end

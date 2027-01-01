/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SectionBounds
import EquationRicci
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeRicci

/-! # A bounded logarithmic correction for the compact elliptic family -/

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

/-- Use absolute coefficients so that the difference from the
prescribed logarithm is a nonnegative combination of section logs. -/
def spatialCorrection (D : ι → Sc) (a : ι → ℝ) (q : Sc) (ε : ℝ) : G → ℝ :=
  smoothExponent D (fun i => |a i|) ε 0 q 0 0

/-- Both corrections have one lower Hessian bound, independent of
the scale. The lower value bound is only local on the regular locus. -/
def SpatialCorrection (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (D : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℕ → ℝ) : Prop :=
  let p := fun j => spatialCorrection D a q (δ j)
  let z := fun j => smoothExponent D a (δ j) 0 q 0 0
  CanonicalKahlerPotential.IsKahler h → (∀ i, ∃ χ, SectionLaw (D i) χ) →
  (∀ x : Ω, ∀ i, 0 < D i x.val) → (∀ j, δ j ∈ Ioo (0 : ℝ) 1) →
  (∀ j, ContMDiff I 𝓘(ℝ) ∞ (p j)) ∧ (∃ M, ∀ j x, p j x ≤ M) ∧
  (∀ x : Ω, ∃ Z ∈ 𝓝 x, ∃ m : ℝ, ∀ j, ∀ y ∈ Z, m ≤ p j y.val) ∧
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j x v,
    0 ≤ B * h.inner x v v + localDdc (p j) x v (J x v) ∧
    localDdc (z j) x v (J x v) ≤ B * h.inner x v v + localDdc (p j) x v (J x v)

/-- The source of the Schwarz comparison is bounded below after the
same correction. There is no two-sided bound on the Ricci tensor. -/
def SpatialCurvature (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (D : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℕ → ℝ)
    (A A₀ : Form E G 2) (l : ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc) : Prop :=
  CanonicalKahlerPotential.IsKahler h → (∀ i, ∃ χ, SectionLaw (D i) χ) →
  (∀ x : Ω, ∀ i, 0 < D i x.val) → (∀ j, δ j ∈ Ioo (0 : ℝ) 1) →
  IsSemipositive11 A → IsClosedReal11 A₀ → 0 < l →
  (∀ j x v, 0 ≤ A₀ x ![v,J x v] + δ j * canonicalFundamentalForm h x ![v,J x v] +
    localDdc (r j) x v (J x v)) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    A + δ j • canonicalFundamentalForm h + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity (fun x =>
    ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) l q (u j) (r j) x)))) →
  ∃ (p : ℕ → Sc) (B M : ℝ), 0 ≤ B ∧ (∀ j x, p j x ≤ M) ∧
    (∀ x : Ω, ∃ Z ∈ 𝓝 x, ∃ m : ℝ, ∀ j, ∀ y ∈ Z, m ≤ p j y.val) ∧
    ∀ j x v, let H := B * h.inner x v v + localDdc (p j) x v (J x v)
      0 ≤ H ∧ -(l * (g j).inner x v v) - H ≤ ricciTensorBilin (g j) x v v


end MMPCheck.Projective
end

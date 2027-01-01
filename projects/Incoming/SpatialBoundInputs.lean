/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import EquationRicci
import SpatialSmoothingResolution

/-! # A uniform potential bound for the unnormalized smoothing equation -/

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

local notation "Sc" => C^∞⟮I, G; ℝ⟯
variable {ι : Type*} [Fintype ι]

/-- The relative density is not divided by a mass depending on the
smoothing scale. The reference probability is for the moment bound. -/
def spatialDensity (t : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℝ) (x : G) : ℝ :=
  Real.exp (q x) * ∏ i, (t i x + δ) ^ a i

/-- A single fixed duration. The regularized old potentials have a
common bound. The conclusion supplies the new bound required by the
compact error estimate for every j. -/
def SpatialBound (h : SmoothRiemannianMetric I G) (A : Form E G 2)
    (t : ι → Sc) (a : ι → ℝ) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (q : Sc) (u r : ℕ → Sc) (l : ℝ) : Prop :=
  let ν := vol h
  let μ := (ν univ)⁻¹ • ν
  CanonicalKahlerPotential.IsKahler h → IsClosedReal11 A → IsSemipositive11 A →
  (∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, PosAt A x) →
  (∀ i y, 0 ≤ t i y) → (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  HasKltSmoothing μ (fun j => spatialDensity t a q (δ j)) (spatialDensity t a q 0) →
  0 < l → (∃ B : ℝ, ∀ j x, |r j x| ≤ B) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    (A + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity
    (fun x => ENNReal.ofReal (Real.exp (smoothExponent t a (δ j) l q (u j) (r j) x)))) →
  ∃ R : ℝ, 0 ≤ R ∧ ∀ j x, |u j x| ≤ R

end MMPCheck.Projective
end

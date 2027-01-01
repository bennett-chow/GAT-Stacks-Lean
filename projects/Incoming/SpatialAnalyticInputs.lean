/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSchwarzInputs
import SpatialGainInputs
import SectionRealization

/-! # Analytic input for the spatial estimate after the corrected trace bound -/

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
/-- Every compact family from the scheme has a metric lower bound
on regular neighborhoods. The elliptic clock stays fixed. -/
def SpatialLocalFloor (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℕ → ℝ)
    (A A₀ : Form E G 2) (l : ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc) : Prop :=
  Dense (Ω : Set G) → CanonicalKahlerPotential.IsKahler h →
  nativeDiscPointAxes E (fun y i => D i y) →
  (∀ x : Ω, ∀ i, 0 < D i x.val) → (∀ j, δ j ∈ Ioo (0 : ℝ) 1) →
  IsSemipositive11 A → IsClosedReal11 A₀ → SpatialStrictPole Ω h A → 0 < l →
  (∀ j x v, 0 ≤ A₀ x ![v,J x v] + δ j * canonicalFundamentalForm h x ![v,J x v] +
    localDdc (r j) x v (J x v)) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    A + δ j • canonicalFundamentalForm h + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity (fun x =>
    ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) l q (u j) (r j) x)))) →
  (∃ B : ℝ, ∀ j x, |u j x| ≤ B) →
  ∀ x : Ω, ∃ Z ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∀ j, ∀ y ∈ Z, ∀ v : E,
    c * h.inner y.val v v ≤ (g j).inner y.val v v

/-- Local PDE estimates after obtaining the lower metric bound.
The old input is smooth locally by its eventual exact formula. -/
def SpatialInteriorGain (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (s t : ℝ) (v : S → ℝ) : Prop :=
  let l := (2 * (t - s))⁻¹
  ∀ (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc),
    (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
    OldValues Ω C P Y h s v δ r →
    (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
    (∀ j, canonicalFundamentalForm (g j) =
      (P + t • Y + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) →
    (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity (fun x =>
      ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) l q (u j) (r j) x)))) →
    (∃ B : ℝ, ∀ j x, |u j x| ≤ B) →
    (∀ x : Ω, ∃ Z ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∀ j, ∀ y ∈ Z, ∀ v : E,
      c * h.inner y.val v v ≤ (g j).inner y.val v v) →
    ∀ x, ∃ U : Set (κ → ℂ), IsOpen U ∧ 0 ∈ U ∧
      Real.HasInteriorGain U (fun j z => u j (C.chart x z).val)

/-- Recover the local input to both schemes from the pole, local
elliptic gain and geometric disk tests. -/
def SpatialAnalytic (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (s t : ℝ) (v : S → ℝ) (A : Form E Ω 2) (R : Form E G 2)
    (e : Ω → Module.Basis κ ℂ E) : Prop :=
  Dense (Ω : Set G) → CanonicalKahlerPotential.IsKahler h →
  nativeDiscPointAxes E (fun y i => D i y) → (∀ x : Ω, ∀ i, 0 < D i x.val) →
  IsSemipositive11 (P + t • Y) → IsClosedReal11 (P + s • Y) →
  SpatialStrictPole Ω h (P + t • Y) → s < t →
  ∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (σ : Measure Ω) (P₀ : Set (Ω → ℝ)) (m₀ : (Ω → ℝ) → Measure Ω),
    C.HasStokesModel Z L σ P₀ m₀ → CenteredChart C A e →
    IsClosedReal11 R → SpatialTests Ω C (P + t • Y) R L →
    SpatialInteriorGain Ω C h P Y D a q s t v → SpatialLocal Ω C L h P Y D a q s t v


end MMPCheck.Projective
end

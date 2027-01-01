/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDiskInputs
import SpatialSupplyInputs
import RicciFlow.Analysis.Elliptic.InteriorBootstrap

/-! # Nested patches and recentering from the actual regular charts -/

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
/-- The same chart formula gives all local changes of center, even
when no continuous choice of the preferred bases has been made. -/
def SpatialRecenter (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) : Prop :=
  CenteredChart C A e → (∀ x, map (C.chart x) (𝓝 0) = 𝓝 x) ∧ C.HasRecentering

/-- Tests with small carrier, before solving any equation. -/
def SpatialTests (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (L : Λ → Real.LeviMean S) : Prop :=
  ∀ x : Ω, ∃ Z ∈ 𝓝 x, ∀ i, (L i).carrier ⊆ C.inclusion '' Z →
    LiftedSpatialTest Ω C A R (L i)

/-- The two local estimates concern only the genuine compact family.
Neither mean inequalities nor extension values are inputs. -/
def SpatialGain (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (h : SmoothRiemannianMetric I G) (g : ℕ → SmoothRiemannianMetric I G)
    (u : ℕ → Sc) : Prop :=
  ∀ x : Ω, (∃ Z ∈ 𝓝 x, ∃ l : ℝ, 0 < l ∧ ∀ᶠ j in atTop,
    ∀ y ∈ Z, ∀ v : E, l * h.inner y.val v v ≤ (g j).inner y.val v v) ∧
    ∃ U : Set (κ → ℂ), IsOpen U ∧ 0 ∈ U ∧
      Real.HasInteriorGain U (fun j z => u j (C.chart x z).val)

/-- Choose nested compact sets inside the simultaneous domain of
the physical lower bound, the tests and the derivative estimates. -/
def SpatialPatchChoice (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (L : Λ → Real.LeviMean S)
    (h : SmoothRiemannianMetric I G) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (u : ℕ → Sc) (V : ℕ → S → ℝ) : Prop :=
  Topology.IsOpenEmbedding C.inclusion → (∀ x, map (C.chart x) (𝓝 0) = 𝓝 x) →
  SpatialTests Ω C A R L → CanonicalKahlerPotential.IsKahler h →
  IsClosedReal11 R → Tendsto δ atTop (𝓝 0) →
  (∀ j, CanonicalKahler.Hermitian (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    A + δ j • canonicalFundamentalForm h + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, ∀ x : Ω, V j (C.inclusion x) = u j x.val) →
  SpatialGain Ω C h g u → SpatialPatches Ω C L V

/-- The remaining analytic estimates at a fixed step. -/
def SpatialEstimates (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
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
    SpatialGain Ω C h g u

/-- Supply the actual local input of spatial_supply from physical
estimates and the geometric description of the tests. -/
def SpatialGainLocal (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (s t : ℝ) (v : S → ℝ) (A : Form E Ω 2) (R : Form E G 2)
    (e : Ω → Module.Basis κ ℂ E) : Prop :=
  ∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (σ : Measure Ω) (P₀ : Set (Ω → ℝ)) (m₀ : (Ω → ℝ) → Measure Ω),
    C.HasStokesModel Z L σ P₀ m₀ → CenteredChart C A e →
    CanonicalKahlerPotential.IsKahler h → IsClosedReal11 R →
    SpatialTests Ω C (P + t • Y) R L → SpatialEstimates Ω C h P Y D a q s t v →
    SpatialLocal Ω C L h P Y D a q s t v


end MMPCheck.Projective
end

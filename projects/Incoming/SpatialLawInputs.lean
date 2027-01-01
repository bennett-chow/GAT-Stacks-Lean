/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CompactJet
import SpatialBound
import ChartTop
import EquationRicci
import FrameRealization
import CenteredMetric
import InteriorSequenceInputs

/-! # The regular chart equation from a compact smooth step -/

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
open MeasureTheory.RegularMassChart
variable {ι : Type*} [Fintype ι]

/-- Use the actual Riemannian basis density of the compact reference.
The expression includes the factorial from the Kähler volume. -/
def spatialLog (Ω : TopologicalSpace.Opens G) (e : Ω → Module.Basis κ ℂ E)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (x : Ω) : ℝ :=
  Real.log (kltCoefficient (e x) h x.val / 2 ^ n * W x)

/-- The top coefficient of the regularized metric satisfies the
regular chart law. The input v is approximated only pointwise on
the open set and the extension V is used only there. -/
def SpatialLaw (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E G 2) (A' : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc)
    (τ : ℝ) (v : S → ℝ) (V : ℕ → S → ℝ) : Prop :=
  let W := fun x : Ω => spatialDensity D a q 0 x.val
  CenteredChart C A' e → (∀ x, (C.background x).IsHermitian) →
  (∀ x : Ω, ∀ v : E, A x.val ![v,J x.val v] = A' x ![v,J x v]) →
  CanonicalKahler.Hermitian h → (∀ i y, 0 ≤ D i y) → (∀ x : Ω, ∀ i, 0 < D i x.val) →
  (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
  (∀ x : Ω, Tendsto (fun j => r j x.val) atTop (𝓝 (v (C.inclusion x)))) →
  (∀ j, CanonicalKahler.Hermitian (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    (A + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity (fun x =>
    ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) (2 * τ)⁻¹ q (u j) (r j) x)))) →
  (∀ j, ∀ x : Ω, u j x.val = V j (C.inclusion x)) →
  C.HasApproximateLaw V τ v (spatialLog Ω e h W)

/-- Recover the exact same logarithm from any single positive slice
whose chart speed is the physical speed. -/
def SpatialReference (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (e : Ω → Module.Basis κ ℂ E) (A : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (g : SmoothRiemannianMetric I Ω)
    (u d R : Ω → ℝ) : Prop :=
  CenteredChart C A e → (∀ x, 0 < W x) → Continuous W → Continuous d →
  CanonicalKahler.Hermitian g →
  (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) → (∀ x, (C.spatialMatrix u x).PosDef) →
  (∀ x, d x = C.volumeSpeed R u x) →
  (∃ hu : ContMDiff I 𝓘(ℝ) ∞ u, canonicalFundamentalForm g = A + manifoldDdc J u hu) →
  kahlerVolume g = (adaptedVolume (h.restrictOpen Ω) W).withDensity
    (fun x => ENNReal.ofReal (Real.exp (d x / 2))) →
  R = spatialLog Ω e h W

/-- The reference volume in a centered chart, and the speed law for
every metric presented in that chart. Only measurability of the
reference coefficient is used, allowing a discontinuous basis choice. -/
def SpatialFrame (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (e : Ω → Module.Basis κ ℂ E) (A : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (σ : Measure Ω) : Prop :=
  let K := fun x : Ω => kltCoefficient (e x) h x.val / 2 ^ n
  let μ := adaptedVolume (h.restrictOpen Ω) W
  let R := spatialLog Ω e h W
  CenteredChart C A e → IsClosedReal11 A → (∀ x, 0 < W x) → Continuous W →
  Measurable K →
  kahlerVolume (h.restrictOpen Ω) = σ.withDensity (fun x => ENNReal.ofReal (K x)) →
  C.HasVolumeFrame σ μ R ∧
  ∀ (g : SmoothRiemannianMetric I Ω) (u d : Ω → ℝ), CanonicalKahler.Hermitian g →
    (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) → (∀ x, (C.spatialMatrix u x).PosDef) →
    (∃ hu : ContMDiff I 𝓘(ℝ) ∞ u, canonicalFundamentalForm g = A + manifoldDdc J u hu) →
    Continuous d → kahlerVolume g = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (d x / 2))) →
    d = C.volumeSpeed R u

variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The fixed extension and volume data on the regular open, before
choosing any sequence of potentials. -/
def InteriorGeometry (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (σ μ : Measure Ω) : Prop :=
  ∃ (J : Type) (A : Real.PotentialCover C.inclusion J) (m : (Ω → ℝ) → Measure Ω)
    (θ : Measure S), C.HasRegularGeometry σ m A ∧ A.ExtendsLocal ∧
    HasPowerContinuity A.admissible (pushRegularMass C.inclusion m) θ ∧
    HasHigherDensity (μ.map C.inclusion) θ

/-- The local higher derivative and disk bounds needed after the
global scalar bound, on the same chart patches. -/
def SpatialPatches (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (V : ℕ → S → ℝ) : Prop :=
  ∃ K U : Ω → Set (κ → ℂ), (∀ x, C.HasInteriorEstimates x V (K x) (U x)) ∧
    C.HasPatchMargins L K V

/-- The compact equations give all the remaining requirements of
the scalar interior sequence. -/
def SpatialInterior (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E G 2) (A' : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc)
    (τ : ℝ) (v : S → ℝ) (V : ℕ → S → ℝ)
    (L : Λ → Real.LeviMean S) (σ : Measure Ω) (W : Ω → ℝ) : Prop :=
  let μ := adaptedVolume (h.restrictOpen Ω) W
  CenteredChart C A' e → (∀ x, (C.background x).IsHermitian) →
  (∀ x : Ω, ∀ v : E, A x.val ![v,J x.val v] = A' x ![v,J x v]) →
  CanonicalKahler.Hermitian h → (∀ i y, 0 ≤ D i y) → (∀ x : Ω, ∀ i, 0 < D i x.val) →
  (∀ x : Ω, W x = Real.exp (q x.val) * ∏ i, (D i x.val) ^ a i) →
  C.HasVolumeFrame σ μ (spatialLog Ω e h W) → InteriorGeometry Ω C σ μ →
  (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
  (∀ x : Ω, Tendsto (fun j => r j x.val) atTop (𝓝 (v (C.inclusion x)))) →
  (∀ j, CanonicalKahler.Hermitian (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    (A + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity (fun x =>
    ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) (2 * τ)⁻¹ q (u j) (r j) x)))) →
  (∀ j, ∀ x : Ω, u j x.val = V j (C.inclusion x)) →
  (∃ B : ℝ, ∀ j x, |u j x| ≤ B) → SpatialPatches Ω C L V →
  InteriorSequence C L σ μ τ v V


end MMPCheck.Projective
end

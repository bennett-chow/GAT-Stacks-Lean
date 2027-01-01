/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialOld
import SpatialSchemeInputs

/-! # Supplying the compact approximants at one spatial step -/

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

open DifferentialGeometry.DifferentialForm (pullback)

/-- Positive exponential equation at a fixed smooth class. Both
volumes include the same factorial. No mass normalization is allowed. -/
def PositiveStepSolver (h : SmoothRiemannianMetric I G) : Prop :=
  ∀ B : Form E G 2, IsClosedReal11 B → (∀ x, PosAt B x) → ∀ l : ℝ, 0 < l → ∀ z : Sc,
  ∃ (g : SmoothRiemannianMetric I G) (u : Sc), CanonicalKahlerPotential.IsKahler g ∧
    canonicalFundamentalForm g = B + manifoldDdc J u u.contMDiff ∧
    kahlerVolume g = (kahlerVolume h).withDensity
      (fun x => ENNReal.ofReal (Real.exp (l * u x + z x)))

/-- Convert a single proper-clock comparison pole to a pole with the
compact reference as its lower Hessian bound. -/
def SpatialPole (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (A χ : Form E Ω 2) (b : ℝ) : Prop :=
  let β := pullback (Subtype.val : Ω → G) contMDiff_subtype_val (canonicalFundamentalForm h)
  CanonicalKahlerPotential.IsKahler h → 0 < b → ComparisonPoles b A χ →
  (∀ t ∈ Ioo 0 b, IsClosedReal11 (P + t • Y)) →
  (∀ t ∈ Ioo 0 b, ∀ x : Ω, ∀ v : E, (P + t • Y) x.val ![v,J x.val v] =
    (A + t • χ) x ![v,J x v]) →
  ∃ ℓ : C^∞⟮I, Ω; ℝ⟯, (∀ x, ℓ x ≤ 0) ∧ (∀ z, IsCompact {x | z ≤ ℓ x}) ∧
    ∀ x, SemiposAt (β + manifoldDdc J ℓ ℓ.contMDiff) x

/-- The old potential agrees locally with the continuous input plus
one fixed smooth correction times the prescribed scale. -/
def OldValues (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (P Y : Form E G 2) (h : SmoothRiemannianMetric I G)
    (s : ℝ) (v : S → ℝ) (δ : ℕ → ℝ) (r : ℕ → Sc) : Prop :=
  (∃ B : ℝ, ∀ j x, |r j x| ≤ B) ∧
  (∀ x : Ω, Tendsto (fun j => r j x.val) atTop (𝓝 (v (C.inclusion x)))) ∧
  (∃ ℓ : C^∞⟮I, Ω; ℝ⟯, ∀ K : Set Ω, IsCompact K → ∃ U : Set Ω, IsOpen U ∧ K ⊆ U ∧
    ∀ᶠ j in atTop, ∀ x ∈ U, r j x.val = v (C.inclusion x) + δ j * ℓ x) ∧
  ∀ j x v, 0 ≤ (P + s • Y) x ![v,J x v] + δ j * canonicalFundamentalForm h x ![v,J x v] +
    localDdc (r j) x v (J x v)

/-- The old input needs only nonnegative chart values at each center. -/
def SpatialRegularization (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (A χ : Form E Ω 2)
    (b s : ℝ) (v : S → ℝ) (δ : ℕ → ℝ) : Prop :=
  Dense (Ω : Set G) → CanonicalKahlerPotential.IsKahler h → 0 < b → ComparisonPoles b A χ →
  (∀ t ∈ Ico 0 b, IsClosedReal11 (P + t • Y) ∧ IsSemipositive11 (P + t • Y)) →
  (∀ t ∈ Ico 0 b, ∀ x : Ω, ∀ v : E, (P + t • Y) x.val ![v,J x.val v] =
    (A + t • χ) x ![v,J x v]) →
  s ∈ Ico 0 b → CenteredChart (C.atTime H s) (A + s • χ) e →
  Continuous v → (∀ x, ContDiffAt ℝ ∞ ((v ∘ C.inclusion) ∘ C.chart x) 0) →
  (∀ x w, 0 ≤ ((C.atTime H s).spatialMatrix (v ∘ C.inclusion) x).chartValue w) →
  (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
  ∃ r : ℕ → Sc, OldValues Ω C P Y h s v δ r

/-- What local regularity must give for an arbitrary bounded family
of solutions. The prescribed values outside the image never enter
the patch estimates or the disk tests. -/
def SpatialLocal (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (h : SmoothRiemannianMetric I G)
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
    SpatialPatches Ω C L (fun j =>
      Function.extend C.inclusion (fun x : Ω => u j x.val) (0 : S → ℝ))

/-- Separate fixed positive-exponent solvability and local estimates
from the construction of a common approximating sequence. -/
def SpatialSupply (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (A χ : Form E Ω 2)
    (k : SmoothRiemannianMetric IF B) (f : G → B)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (L : Λ → Real.LeviMean S) (b s t : ℝ) (v : S → ℝ) : Prop :=
  Dense (Ω : Set G) → CanonicalKahlerPotential.IsKahler h → 0 < b → ComparisonPoles b A χ →
  (∀ t ∈ Ico 0 b, IsClosedReal11 (P + t • Y) ∧ IsSemipositive11 (P + t • Y)) →
  (∀ t ∈ Ico 0 b, ∀ x : Ω, ∀ v : E, (P + t • Y) x.val ![v,J x.val v] =
    (A + t • χ) x ![v,J x v]) →
  s ∈ Ico 0 b → CenteredChart (C.atTime H s) (A + s • χ) e →
  Continuous v → (∀ x, ContDiffAt ℝ ∞ ((v ∘ C.inclusion) ∘ C.chart x) 0) →
  (∀ x w, 0 ≤ ((C.atTime H s).spatialMatrix (v ∘ C.inclusion) x).chartValue w) →
  s < t → t < b → (∀ i y, 0 ≤ D i y) → Function.Injective C.inclusion →
  PositiveStepSolver h → SpatialLocal Ω (C.atTime H t) L h P Y D a q s t v →
  SpatialApproximants Ω (C.atTime H t) L h k f P Y D a q s t v


end MMPCheck.Projective
end

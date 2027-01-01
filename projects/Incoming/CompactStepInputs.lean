/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SectionBounds
import SignedLoss
import CohomologicalTrace

/-! # From a regularized discrepancy formula to the compact smoothing estimates -/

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


open FCapacityReferenceVolumeRicciProof

variable {ι : Type*} [Fintype ι]

/-- The actual signed term on the resolution. Only components with
nonzero discrepancy need to be indexed. -/
def divisorTerm (t : ι → C^∞⟮I, G; ℝ⟯) (χ : ι → Form E G 2) (a : ι → ℝ)
    (δ : ℝ) (x : G) (v : TangentSpace I x) : ℝ :=
  ∑ i, a i * (χ i x ![v,J x v] +
    localDdc (fun y => Real.log (δ + t i y)) x v (J x v))

/-- All data pertain to one fixed elliptic step. The hypotheses on
the discrepancy classes concern only their fixed intersections.
The metrics and potentials are the actual compact smoothings. -/
structure CompactStep {d : ℕ} (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (h : SmoothRiemannianMetric I G) (A : Form E G 2) (t : ι → C^∞⟮I, G; ℝ⟯)
    (χ : ι → Form E G 2) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (u : ℕ → C^∞⟮I, G; ℝ⟯) (M : ℝ) : Prop where
  dim : Module.finrank ℂ E = d + 1
  paired : IsComplexPairedBasis b
  ref : CanonicalKahlerPotential.IsKahler h
  background : IsClosedReal11 A
  sectionLaw : ∀ i, SectionLaw (t i) (χ i)
  null : ∀ i, vol h {x | t i x = 0} = 0
  exceptional : ∀ i, traceIntersection b A (χ i) = 0
  regular : ∀ j, δ j ∈ Ioo (0 : ℝ) 1
  small : Tendsto δ atTop (𝓝 0)
  kahler : ∀ j, CanonicalKahlerPotential.IsKahler (g j)
  bound : ∀ j x, |u j x| ≤ M
  formula : ∀ j, canonicalFundamentalForm (g j) =
    (A + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff

/-- A nonnegative integrable majorant in the same metrics, without
postulating any error estimate along the sequence. -/
def DivisorLoss (t : ι → C^∞⟮I, G; ℝ⟯) (χ : ι → Form E G 2) (a : ι → ℝ)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) : Prop :=
  ∃ e : ℕ → G → ℝ, (∀ j, Integrable (e j) (vol (g j))) ∧ (∀ j x, 0 ≤ e j x) ∧
    (∀ j x v, |divisorTerm t χ a (δ j) x v| ≤ e j x * (g j).inner x v v) ∧
    Tendsto (fun j => ∫ x, e j x ∂vol (g j)) atTop (𝓝 0)

variable {d : ℕ}

/-- Feed compact smoothing into the trace estimate. The solution
background need only dominate the marked form, which may degenerate.
The coefficient m allows a negative marked term in the old smoothing. -/
def CompactEstimate (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (h : SmoothRiemannianMetric I G) (A : Form E G 2) (t : ι → C^∞⟮I, G; ℝ⟯)
    (χ : ι → Form E G 2) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (u : ℕ → C^∞⟮I, G; ℝ⟯) (M : ℝ)
    (k : SmoothRiemannianMetric IF B) (f : G → B) : Prop :=
  CompactStep b h A t χ δ g u M → 0 ≤ M →
  ∀ (a : ι → ℝ) (l m c : ℝ), 0 ≤ l → 0 ≤ m → 0 < c →
    (∀ x v, c * SchwarzPotential.pullbackValue k f x v ≤ A x ![v,J x v]) →
    (∀ j x v, -(l * (g j).inner x v v) - m * SchwarzPotential.pullbackValue k f x v -
      divisorTerm t χ a (δ j) x v ≤ ricciTensorBilin (g j) x v v) →
    ∃ e : ℕ → G → ℝ,
      (∀ j, SmoothingStep (g j) k f l m (2 * c) (2 * (Module.finrank ℂ E : ℝ))
        M (u j) (e j)) ∧
      Tendsto (fun j => ∫ x, e j x ∂vol (g j)) atTop (𝓝 0)

end MMPCheck.Projective
end

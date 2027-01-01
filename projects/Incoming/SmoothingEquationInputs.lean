/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CompactEstimate
import ScalarMeasure

/-! # The unnormalized equation and the fixed reference curvature -/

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
open FCapacityReferenceVolumeRicciProof

variable {ι : Type*} [Fintype ι]

/-- No additive renormalization of the implicit equation. The fixed
smooth summand includes the log of the reference density relative to h. -/
def smoothExponent (t : ι → C^∞⟮I, G; ℝ⟯) (a : ι → ℝ) (δ l : ℝ)
    (q u r : C^∞⟮I, G; ℝ⟯) (x : G) : ℝ :=
  l * (u x - r x) + q x + ∑ i, a i * Real.log (δ + t i x)

/-- The signed background identity uses the reference metric only.
The lower inequality permits the product loss in the old smoothing. -/
structure SmoothingEquation (h : SmoothRiemannianMetric I G) (A A₀ : Form E G 2)
    (t : ι → C^∞⟮I, G; ℝ⟯) (χ : ι → Form E G 2) (a : ι → ℝ) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (q : C^∞⟮I, G; ℝ⟯)
    (u r : ℕ → C^∞⟮I, G; ℝ⟯) (l c : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B) : Prop where
  rate : 0 < l
  scale : 0 < c
  major : ∀ x v, c * SchwarzPotential.pullbackValue k f x v ≤ A x ![v,J x v]
  previous : ∀ j x v, -(δ j * SchwarzPotential.pullbackValue k f x v) ≤
    A₀ x ![v,J x v] + δ j * canonicalFundamentalForm h x ![v,J x v] +
      localDdc (r j) x v (J x v)
  affine : ∀ x v, l * (A₀ x ![v,J x v] - A x ![v,J x v]) =
    ricciFormAt h x v (J x v) - localDdc q x v (J x v) +
      ∑ i, a i * χ i x ![v,J x v]
  mass : ∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity
    (fun x => ENNReal.ofReal (Real.exp (smoothExponent t a (δ j) l q (u j) (r j) x)))

variable {d : ℕ}

/-- The exact identity is prior to the absolute trace bound. The
integrated error is measured using the very metrics in the equation. -/
def EquationEstimate (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (h : SmoothRiemannianMetric I G) (A A₀ : Form E G 2)
    (t : ι → C^∞⟮I, G; ℝ⟯) (χ : ι → Form E G 2) (a : ι → ℝ) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (q : C^∞⟮I, G; ℝ⟯)
    (u r : ℕ → C^∞⟮I, G; ℝ⟯) (l c M : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B) : Prop :=
  CompactStep b h A t χ δ g u M → 0 ≤ M →
  SmoothingEquation h A A₀ t χ a δ g q u r l c k f →
    (∀ j x v, ricciTensorBilin (g j) x v v = -(l * (g j).inner x v v) +
      l * (A₀ x ![v,J x v] + δ j * canonicalFundamentalForm h x ![v,J x v] +
        localDdc (r j) x v (J x v)) - divisorTerm t χ a (δ j) x v) ∧
    ∃ e : ℕ → G → ℝ,
      (∀ j, SmoothingStep (g j) k f l l (2 * c) (2 * (Module.finrank ℂ E : ℝ))
        M (u j) (e j)) ∧
      Tendsto (fun j => ∫ x, e j x ∂vol (g j)) atTop (𝓝 0)

end MMPCheck.Projective
end

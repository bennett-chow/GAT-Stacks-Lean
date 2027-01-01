/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ChartTop
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
import RicciFlow.Analysis.Elliptic.ChartDisks

/-! # Constructing the Kähler metric of a regular elliptic output -/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

open Matrix
open scoped Matrix ComplexOrder
local notation "d" => Module.finrank ℂ E
local notation "ι" => Fin d

variable {S : Type*}

/-- Center each preferred chart in the specified complex basis. Only
the background form needs to be read in coordinates. -/
def CenteredChart (C : RegularMassChart G S d) (A : Form E G 2)
    (e : G → Module.Basis ι ℂ E) : Prop :=
  ∀ x, (∀ z, C.chart x z = (extChartAt I x).symm
      (extChartAt I x x + (e x).equivFun.symm z)) ∧
    ∀ v : E, A x ![v, JJ x v] = 2 * (C.background x).chartValue (star ((e x).equivFun v))

/-- The real operator on the original manifold equals twice the
centered matrix evaluation, including both real directions. -/
def CenteredLevi (C : RegularMassChart G S d) (A : Form E G 2)
    (e : G → Module.Basis ι ℂ E) : Prop :=
  CenteredChart C A e → ∀ u : G → ℝ,
    (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) →
    ∃ hu : ContMDiff I 𝓘(ℝ) ∞ u, ∀ (x : G) (v : E),
      (A + manifoldDdc JJ u hu) x ![v, JJ x v] =
        2 * (C.spatialMatrix u x).chartValue (star ((e x).equivFun v))

variable [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [BorelSpace S]

/-- On a fixed proper slice, realize every regular output using the
same scalar model and the same physical reference solution. -/
def CenteredMetric (C : RegularMassChart G S d) (A : Form E G 2)
    (e : G → Module.Basis ι ℂ E) : Prop :=
  CenteredChart C A e → IsClosedReal11 A →
  ∀ {Λ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Λ → Real.LeviMean S) (σ μ : Measure G) (r : G → ℝ)
    (P : Set (G → ℝ)) (m : (G → ℝ) → Measure G),
    C.HasStokesModel V L σ P m → C.HasVolumeFrame σ μ r →
  ∀ u ∈ C.regularOutputs L, ∀ (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (h : SmoothRiemannianMetric I G), CanonicalKahler.Hermitian h →
    canonicalFundamentalForm h = A + manifoldDdc JJ u hu →
    kahlerVolume h = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (C.volumeSpeed r u x / 2))) →
  ∀ v ∈ C.regularOutputs L, ∃ (g : SmoothRiemannianMetric I G) (hv : ContMDiff I 𝓘(ℝ) ∞ v),
    CanonicalKahlerPotential.IsKahler g ∧
    canonicalFundamentalForm g = A + manifoldDdc JJ v hv ∧
    m v = kahlerVolume g ∧ ∀ x, FrameQuadratic (e x) g x (C.spatialMatrix v x)

end MMPCheck.Projective
end

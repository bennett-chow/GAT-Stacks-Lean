/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ExceptionalIntersection
import CompactStepInputs

/-! # From component charts to the compact step -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

/-- A chart at each point of the compact resolution for the given
component. Different components may use different regular opens. -/
def ComponentCharts (h : SmoothRiemannianMetric I G) (A : Form E G 2)
    (d : ℕ) (t : Sc) : Prop :=
  ∃ Ω : TopologicalSpace.Opens G, (∀ᵐ x ∂vol h, x ∈ Ω) ∧ (∀ x : Ω, 0 < t x.val) ∧
    ∀ L : C^∞⟮I, Ω; ℝ⟯, (∀ x, L x = 1 - Real.log (t x.val)) →
    ∀ z : G, ∃ O : Set G, IsOpen O ∧ z ∈ O ∧
      nativeDiscAdaptedPatch L (h.restrictOpen Ω)
        (pullback (Subtype.val : Ω → G) contMDiff_subtype_val A) d {x | x.val ∈ O}

/-- Use the very same diagonal curvature law as in the signed estimate.
Neither the nullity nor the intersection is part of the patch data. -/
def ComponentIntersection {d : ℕ} (b : Module.Basis (Fin ((d + 2) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A χ : Form E G 2) (t : Sc) : Prop :=
  Module.finrank ℂ E = d + 2 → IsComplexOriented b →
  CanonicalKahlerPotential.IsKahler h → IsClosedReal11 A →
  SectionLaw t χ → ComponentCharts h A d t →
    vol h {x | t x = 0} = 0 ∧
    traceIntersection (d := d + 1) (b.reindex (finCongr (by omega))) A χ = 0

variable {ι : Type*}

/-- The simultaneous input to equation_smoothing, with one real
paired basis for all discrepancy components of either sign. -/
def ResolvedStep (d : ℕ) (h : SmoothRiemannianMetric I G) (A : Form E G 2)
    (t : ι → Sc) (χ : ι → Form E G 2) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (u : ℕ → Sc) (M : ℝ) : Prop :=
  Module.finrank ℂ E = d + 2 → CanonicalKahlerPotential.IsKahler h → IsClosedReal11 A →
  (∀ i, SectionLaw (t i) (χ i)) → (∀ i, ComponentCharts h A d (t i)) →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) → (∀ j x, |u j x| ≤ M) →
  (∀ j, canonicalFundamentalForm (g j) =
    (A + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) →
  ∃ b : Module.Basis (Fin (2 * (d + 2))) ℝ E, CompactStep (d := d + 1) b h A t χ δ g u M

end MMPCheck.Projective
end

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolutionFactors
import ResolvedStep
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointaxes
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforms

/-! # The compact step from local squared norms on the resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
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
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


/-- The local metric factor stays positive even at the zero of the
holomorphic equation. No transition functions are selected. -/
def SectionGerms (t : Sc) : Prop :=
  ∀ p : G, ∃ (f : G → ℂ) (H : G → ℝ),
    ∀ᶠ y in 𝓝 p, ContMDiffAt IC 𝓘(ℂ) ∞ f y ∧ ContMDiffAt II 𝓘(ℝ) ∞ H y ∧
      0 < H y ∧ t y = H y * ‖f y‖ ^ 2

/-- Determine the smooth curvature at the zeros by agreement on a
dense open, using the full alternating form on that open. -/
def SectionRealization (t : Sc) : Prop :=
  SectionGerms t → Dense {y | 0 < t y} →
  ∃! χ : Form E G 2, SectionLaw t χ ∧ ∀ y, 0 < t y →
    ∀ v w, χ y ![v, w] = -localDdc (fun z => Real.log (t z)) y v w

/-- The same smooth weights and local reduced equations generate both
the curvature forms and the axis charts for the exceptional intersection.
Only the metric class and size bounds of the compact steps enter here. -/
def ResolutionStep [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (s : X ⟶ Sℂ)
    (a b : ℕ) (j : M ⟶ Proj (gradeℂ a)) (k : X ⟶ Proj (gradeℂ b))
    (r : G → (Sℂ ⟶ M)) {ι : Type*} [Finite ι] (z : ι → M)
    (d : ℕ) (h : SmoothRiemannianMetric II G) (A : Form E G 2) (t : ι → Sc)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric II G) (u : ℕ → Sc) (R : ℝ) : Prop :=
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (r y)
  IsClosedImmersion j → IsClosedImmersion k → j ≫ baseℂ a = p ≫ s → k ≫ baseℂ b = s →
  (∀ x, IsIntegrallyClosed (X.presheaf.stalk x)) →
  Order.krullDim X = ↑(d + 2 : ℕ) → ResolutionCoordinates p z (d + 2) →
  (∀ y, r y ≫ p ≫ s = 𝟙 _) → nativeDiscPointSections E m ε →
  Module.finrank ℂ E = d + 2 → CanonicalKahlerPotential.IsKahler h →
  nativeDiscPointAmbient (gradeℂ b) (p ≫ k) MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
    m ε A →
  (∀ y i, 0 < t i y ↔ ¬ z i ⤳ m y) →
  nativeDiscPointAxes E (fun y i => t i y) →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) → (∀ j x, |u j x| ≤ R) →
  (∀ j, canonicalFundamentalForm (g j) =
    (A + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) →
  IsSemipositive11 A ∧ ∃ (χ : ι → Form E G 2) (b : Module.Basis (Fin (2 * (d + 2))) ℝ E),
    CompactStep (d := d + 1) b h A t χ δ g u R ∧
    ∀ i y, 0 < t i y → ∀ v w,
      χ i y ![v, w] = -localDdc (fun z => Real.log (t i z)) y v w

end MMPCheck.Projective
end

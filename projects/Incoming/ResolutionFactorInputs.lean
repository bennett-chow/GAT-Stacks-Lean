/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ProjectedFactors
import ProjectiveInverseRow
import CrossingResolution
import ResolutionDimension
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpositive
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectedValues

/-! # Exceptional components on the prescribed projective resolution -/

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


/-- Each branch point may use its own affine patch. Only evaluations
and the exceptional locus must agree near the point. -/
def ProjectionAt (p : M ⟶ X) (m : G → M) (A : Form E G 2) (d : ℕ) (y : G) : Prop :=
  ∃ (U : X.Opens) (hU : IsAffineOpen U) (_ : Nonempty U) (_ : IsNoetherianRing Γ(X, U))
    (_ : IsIntegrallyClosed Γ(X, U)) (_ : Algebra ℂ Γ(X, U))
    (l : ℕ) (z : Fin l → Γ(X, U)) (e : G → Γ(X, U) →ₐ[ℂ] ℂ) (ρ : G → Fin l → ℂ),
    Algebra.trdeg ℂ Γ(X, U) ≤ ↑(d + 2) ∧ ContMDiffAt IC 𝓘(ℂ, Fin l → ℂ) ∞ ρ y ∧
    (∀ᶠ w in 𝓝 y, ρ w = (fun i => e w (z i)) ∧
      hU.fromSpec ⟨RingHom.ker (e w), RingHom.ker_isPrime (e w)⟩ = p (m w)) ∧
    ∃ H : (Fin l → ℂ) →L[ℝ] (Fin l → ℂ) →L[ℝ] ℝ,
      let D := mfderiv II 𝓘(ℝ, Fin l → ℂ) ρ y
      ∀ u v, A y ![u, J y v] = H (D u) (D v)

/-- The ambient Levi form is measured in its own incident patch.
Axis germs use the prescribed sections and actual exceptional labels. -/
def ResolutionFactors [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (s : X ⟶ Sℂ)
    (a b : ℕ) (j : M ⟶ Proj (gradeℂ a)) (k : X ⟶ Proj (gradeℂ b))
    (r : G → (Sℂ ⟶ M)) {ι : Type*} [Finite ι] (z : ι → M)
    (d : ℕ) (h : SmoothRiemannianMetric II G) (A : Form E G 2) (t : ι → Sc) : Prop :=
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
  (∀ y, ∃ c : OpenPartialHomeomorph G (Model (d + 2)), y ∈ c.source ∧ c y = 0 ∧
    ContMDiffOn IC 𝓘(ℂ, Model (d + 2)) ∞ c c.source ∧
    ContMDiffOn 𝓘(ℂ, Model (d + 2)) IC ∞ c.symm c.target ∧
    ∃ (I : Finset ι) (u : ι → Fin (d + 2)), Set.InjOn u (I : Set ι) ∧
      nativeDiscAxisGerms (fun q i => t i q) y c I u) →
  IsSemipositive11 A ∧ ∀ i, ComponentCharts h A d (t i)

end MMPCheck.Projective
end

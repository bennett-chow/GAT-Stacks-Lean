/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ProjectiveBallInputs

/-! # Use the original outgoing distance in the finite centers lemma -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian FCapacityCanonicalApproximation
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
open DifferentialGeometry.DifferentialForm (pullback)

/-- Use the lifted ball estimate only for the cover. The centers and
both distances in the conclusion still belong to the original labels. -/
theorem ball_centers (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {S : Type} [TopologicalSpace S]
    (d : ℝ → S → S → ℝ) : BallCenters E M d := by
  intro data P Q _ _ _ B a b D hD ht j hj ij C hC hor hu
  obtain ⟨Ω, hcon, hsig, c, hc, hs, g, eq, ⟨ν, hfin, hdom⟩, sob⟩ := data
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  exact resolved_centers c hc hs g ν hdom sob B a b d D hD ht
    (Eventually.of_forall fun t x y => (eq t x y).le) j hj ij C hC hor hu

end MMPCheck.Projective
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted application of the intrinsic distance comparison on a regular open.
-/
import RegularOpenDense
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLength

/-! # Intrinsic distances after restricting the regular labels

The inverse image of a nonempty algebraic open is dense. In each chart,
local holomorphic nonvanishing tests give the local length comparison.
The global comparison uses the restriction of the original metric.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Manifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
open private reach_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} [IsIntegral X] {d : ℕ} {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    [T2Space Z] [SigmaCompactSpace Z] [ConnectedSpace Z]

/-- Retaining just the labels over W leaves the intrinsic distance between
any two retained points unchanged, for any smooth metric on the source. -/
theorem regular_open_length (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading d)) [IsClosedImmersion i] (hi : i ≫ projectiveBase d = s)
    (f : OverPoint s → Projectivization ℂ (Fin (d + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f)
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (d + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (lab : Z → OverPoint s) (hg : AnalyticGerms E (fun y => (f y).rep) lab)
    (hd : Order.krullDim X = Module.finrank ℂ E) (W : X.Opens) (hW : Nonempty W)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Z) :
    ∃ h : IsOpen {z : Z | (lab z).val (IsLocalRing.closedPoint ℂ) ∈ W},
      let D : TopologicalSpace.Opens Z := ⟨_, h⟩
      ConnectedSpace D ∧ ∀ x y : D,
        riemannianEDistOf (g.restrictOpen D) x y = riemannianEDistOf g x.val y.val := by
  let r := fun z => (lab z).val
  let m := fun z => r z (IsLocalRing.closedPoint ℂ)
  let ε := fun z => nativeDiscPointEvaluation (r z)
  let : ∀ z, IsLocalHom (ε z) := fun z => Scheme.isLocalHom_stalkClosedPointTo' (r z)
  have himm := analytic_immersion s i hi f hf hl lab hg
  have hsec := (native_disc_marking_pointcompatible d i E r himm).1
  let D : TopologicalSpace.Opens Z := ⟨m ⁻¹' (W : Set X), W.isOpen.preimage hsec.1.1⟩
  have hdense : Dense (D : Set Z) := regular_open_dense s i hi f hf hl lab hg hd W hW
  have hpc := (reach_open W m ε hsec hdense.nonempty).2
  have hconn : ConnectedSpace D := isConnected_iff_connectedSpace.mp ⟨hdense.nonempty, hpc⟩
  have hp := retain_principal m ε hsec W
  have hloc := native_disc_open_local (F := E) D
    (fun z => hp z _ ((chartAt E z).map_source (mem_chart_source _ _))) g
  exact ⟨D.isOpen, hconn, (native_disc_open_length D hdense g hloc).1⟩

end MMPCheck.Projective
end

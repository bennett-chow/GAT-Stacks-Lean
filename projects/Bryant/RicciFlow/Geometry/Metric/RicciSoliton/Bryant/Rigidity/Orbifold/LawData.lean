/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.LawIntegrability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawInputs

/-! # Law's linear input for genuine orbifold fields

This is the isolated-orbifold chart formulation of Law's Proposition 3.1,
Theorem 3.2, and the decay modulo Ricci in Lemma 3.7 (arXiv:2505.20576v4).
The tensor and vector are global objects. Their coordinate representatives on
the regular exterior agree with all the uniformizing lifts. -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N] (E : SmoothExterior g f N)
  (C : NormalEndChart E.metric E.potential)
local notation "L∞" => comap (norm : V → ℝ) atTop
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- One harmonic rotation and its strain on all charts of the source, including the
named exterior representation. The global estimate concerns the unmodified volume. -/
structure LawRotation (K : V →L[ℝ] V) where
  vector : VectorField A
  strain : TensorField A
  endVector : E.VectorRepresentative vector
  endStrain : E.TensorRepresentative strain
  realizes : ∀ p z v w, strain.lift p z (vec2 (I := model) v w) =
    lieDerivMetric (g.lift p) (vector.lift p) z v w
  realizes_end : ∀ y v w, endStrain.field y (vec2 (I := model) v w) =
    lieDerivMetric E.metric endVector.field y v w
  harmonic : ∀ p z, weightedVectorLaplacian (g.lift p) (-(f.lift p)) (vector.lift p) z = 0
  harmonic_end : ∀ y, weightedVectorLaplacian E.metric (-E.potential) endVector.field y = 0
  close : ∃ B : ℝ, ∀ᶠ x in L∞, C.gram x (C.chartField endVector.field x - K x)
    (C.chartField endVector.field x - K x) ≤ B ^ 2
  strain_bounded : ∃ L : ℝ, ∀ᶠ x in L∞,
    normSq0S E.metric (C.chart x) 2 (endStrain.field (C.chart x)) ≤ L
  coefficient : ℝ
  weighted : Integrable (fun p => Real.exp (f p) *
    (strain.corrected g coefficient).normSq g p) g.volume

/-- The local harmonic-vector-to-strain stability law and six coordinate-plane
rotations. No barrier, drift constant, or conclusion about tangency is included. -/
structure LawInput : Prop where
  stability : ∀ p, LawStrainStability (g.lift p) (f.lift p)
  rotations : ∀ i j : Fin 4, i < j → Nonempty (LawRotation E C
    (planeGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

namespace LawRotation
variable {E C} {K : V →L[ℝ] V} (D : LawRotation E C K)

/-- Restricting the intrinsic weighted integral yields precisely Law's smooth
coordinate witness on the exterior. -/
def onExterior : LawRotationData C K where
  field := D.endVector.field
  strain := D.endStrain.field
  realizes := D.realizes_end
  harmonic := D.harmonic_end
  close := D.close
  strain_bounded := D.strain_bounded
  coefficient := D.coefficient
  weighted := by
    have h := D.weighted.integrableOn (s := E.project.target)
    rw [IntegrableOn, ← E.map_volume g.hasVolume_volume,
      (E.project.isOpenEmbedding E.full_source).measurableEmbedding.integrable_map_iff] at h
    have he := fun y => ((D.endStrain.corrected D.coefficient).trace_norm_project y).2
    change Integrable (fun y : N => Real.exp (f (E.project y)) *
      (D.strain.corrected g D.coefficient).normSq g (E.project y)) _ at h
    simp only [E.potential_project, he] at h
    exact h

end LawRotation
end BryantOrbifold

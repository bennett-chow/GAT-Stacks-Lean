import IndexTheory.Topology.DeRhamTwoFormPairing

/-! # Metric independence and orientation reversal of the de Rham pairing -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- The de Rham wedge pairing is independent of the auxiliary Riemannian metric. -/
theorem deRhamTwoFormPairing_changeMetric (g h : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    deRhamTwoFormPairing h o = deRhamTwoFormPairing g o := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  rw [deRhamTwoFormPairing_closed, deRhamTwoFormPairing_closed]
  exact integralTopForm_changeMetric g o h _

/-- Reversing orientation negates the actual de Rham wedge pairing. -/
theorem deRhamTwoFormPairing_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    deRhamTwoFormPairing g o.opposite = -deRhamTwoFormPairing g o := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  change deRhamTwoFormPairing g o.opposite (closedFormToDeRham 2 α) (closedFormToDeRham 2 β) =
    -deRhamTwoFormPairing g o (closedFormToDeRham 2 α) (closedFormToDeRham 2 β)
  rw [deRhamTwoFormPairing_closed, deRhamTwoFormPairing_closed,
    integralTopForm_opposite]

end IndexTheory

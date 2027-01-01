import IndexTheory.Integration.TopFormDensity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-!
# Change of metric for oriented volume forms and top-form densities

The factor is the existing canonical Riemannian volume density. The form
identity follows from metric Gram determinants on a chart basis. The reciprocal
change of the scalar coefficient is then forced by its uniqueness.
-/

open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem volume_chartBasis_evaluation
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    metricVolumeFormAt g o x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx) =
      (if (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx).orientation =
          o.orientation x then (1 : ℝ) else -1) *
        DifferentialGeometry.Integral.Measure.chartDensity g p x := by
  have hgram :
      Matrix.of (fun i j => g.inner x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx i)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx j)) =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g p x := by
    ext i j
    change g.inner x
      (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx i)
      (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx j) =
        (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g p x) i j
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  rw [metricVolumeFormAt_apply_basis_eq_signed_sqrt_det, hgram]
  rfl

variable [T2Space M] [SigmaCompactSpace M]

/-- The actual canonical volume form changes by the same positive density as
the canonical Riemannian measure. -/
theorem metricVolumeFormAt_changeMetric {n : ℕ}
    (g h : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    metricVolumeFormAt h o x =
      DifferentialGeometry.Integral.Measure.riemannianVolumeDensity g h x •
        metricVolumeFormAt g o x := by
  classical
  have hn := o.dimension_eq
  subst n
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) x hx
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [(metricVolumeFormAt h o x).toAlternatingMap.eq_smul_basis_det b,
    ((DifferentialGeometry.Integral.Measure.riemannianVolumeDensity g h x) •
      metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b]
  congr 1
  change metricVolumeFormAt h o x b =
    DifferentialGeometry.Integral.Measure.riemannianVolumeDensity g h x *
      metricVolumeFormAt g o x b
  rw [volume_chartBasis_evaluation h o x x hx, volume_chartBasis_evaluation g o x x hx,
    ← DifferentialGeometry.Integral.Measure.chartDensity_mul_riemannianVolumeDensity
      h g x (mem_chart_source H x)]
  ring

/-- Scalar top-form density cancels the positive change of metric volume. -/
theorem topFormDensity_changeMetric {n : ℕ}
    (g h : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M) :
    topFormDensity g o α x =
      DifferentialGeometry.Integral.Measure.riemannianVolumeDensity g h x *
        topFormDensity h o α x := by
  have heq : ∀ y, α y =
      (DifferentialGeometry.Integral.Measure.riemannianVolumeDensity g h y *
        topFormDensity h o α y) • metricVolumeFormAt g o y := by
    intro y
    rw [eq_topFormDensity_smul h o α y, metricVolumeFormAt_changeMetric g h o y,
      smul_smul, mul_comm]
  exact congrFun (topFormDensity_unique g o α _ heq) x

end IndexTheory

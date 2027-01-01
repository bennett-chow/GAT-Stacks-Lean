import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density

/-! # Chart coefficients of the canonical oriented metric volume -/

open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

attribute [local instance] Classical.propDecidable

/-- The oriented metric volume in a chart basis is its locally constant sign
times the canonical metric density. -/
theorem metricVolumeFormAt_chartBasis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (e : Fin (finrank ℝ E) ≃ Fin n) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    metricVolumeFormAt g o x ((chartBasisFamily (I := I) p hx).reindex e) =
      (if ((chartModelBasis E).reindex e).orientation = o.inChart p x hx then 1 else -1) *
        chartDensity g p x := by
  classical
  let b := (chartBasisFamily (I := I) p hx).reindex e
  let b₀ := (chartModelBasis E).reindex e
  let t := (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ x hx
  have hmap : Orientation.map (Fin n) t.toLinearEquiv b.orientation = b₀.orientation := by
    rw [← b.orientation_map]
    congr 1
    apply Basis.eq_of_apply_eq
    intro i
    change t ((chartBasisFamily (I := I) p hx).reindex e i) = b₀ i
    simp only [b₀, Basis.reindex_apply]
    change t (t.symm ((chartModelBasis E) (e.symm i))) = (chartModelBasis E) (e.symm i)
    exact t.apply_symm_apply ((chartModelBasis E) (e.symm i))
  have horient : b.orientation = o.orientation x ↔ b₀.orientation = o.inChart p x hx := by
    rw [← hmap]
    change b.orientation = o.orientation x ↔
      Orientation.map (Fin n) t.toLinearEquiv b.orientation =
        Orientation.map (Fin n) t.toLinearEquiv (o.orientation x)
    exact (Orientation.map (Fin n) t.toLinearEquiv).injective.eq_iff.symm
  have hgram : Matrix.of (fun i j => g.inner x (b i) (b j)) =
      Matrix.reindex e e (chartGramMatrix g p x) := by
    ext i j
    change g.inner x ((chartBasisFamily (I := I) p hx).reindex e i)
      ((chartBasisFamily (I := I) p hx).reindex e j) =
      chartGramMatrix g p x (e.symm i) (e.symm j)
    rw [Basis.reindex_apply, Basis.reindex_apply, chartGramMatrix_apply,
      chartBasisFamily_apply, chartBasisFamily_apply]
  rw [metricVolumeFormAt_apply_basis_eq_signed_sqrt_det]
  change (if b.orientation = o.orientation x then (1 : ℝ) else -1) *
      Real.sqrt (Matrix.of (fun i j => g.inner x (b i) (b j))).det = _
  rw [horient, hgram, Matrix.det_reindex_self]
  rfl


end IndexTheory

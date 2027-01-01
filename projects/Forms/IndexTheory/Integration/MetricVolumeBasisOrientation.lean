import IndexTheory.Integration.MetricVolumeForm

/-! # Basis orientation from the sign of metric volume -/
noncomputable section
open Module
open scoped Manifold ContDiff
open DifferentialGeometry
namespace IndexTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- A basis is positive precisely when the actual metric volume is positive. -/
theorem metricVolumeFormAt_apply_basis_pos_iff
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    0 < metricVolumeFormAt g o x b ↔ b.orientation = o.orientation x := by
  obtain ⟨c,hc,hco⟩ := exists_pos_metricOrthonormalBasis g o x
    (o.dimension_eq ▸ Module.finrank_pos (R := ℝ) (M := E))
  have h := congrArg (fun A : TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ => A b)
    ((metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det c)
  change metricVolumeFormAt g o x b = metricVolumeFormAt g o x c * c.det b at h
  rw [metricVolumeFormAt_apply_basis g o x c hc hco,one_mul] at h
  rw [h,← c.orientation_eq_iff_det_pos b,hco,eq_comm]

/-- A basis is negative precisely when the actual metric volume is negative. -/
theorem metricVolumeFormAt_apply_basis_neg_iff
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    metricVolumeFormAt g o x b < 0 ↔ b.orientation = -o.orientation x := by
  have h := metricVolumeFormAt_apply_basis_pos_iff g o.opposite x b
  rw [metricVolumeFormAt_opposite] at h
  simpa only [ContinuousAlternatingMap.neg_apply,neg_pos,ManifoldOrientation.opposite_orientation] using h

end IndexTheory

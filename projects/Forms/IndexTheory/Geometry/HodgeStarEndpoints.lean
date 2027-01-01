import IndexTheory.Geometry.SmoothHodgeStar

/-! # Zero-degree endpoints of the actual smooth Hodge star -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise star of a scalar is that scalar times the actual metric volume,
including dimension zero and either orientation. -/
theorem metricHodgeStarAt_zero {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : M)
    (α : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    metricHodgeStarAt (Nat.zero_add n) g o x α = α ![] • metricVolumeFormAt g o x := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hn : Module.finrank ℝ (TangentSpace I x) = n := o.dimension_eq
  let b' := b.reindex (finCongr hn)
  have hb' (i j : Fin n) : g.inner x (b' i) (b' j) = if i=j then 1 else 0 := by
    simpa [b'] using hb ((finCongr hn).symm i) ((finCongr hn).symm j)
  ext v
  rw [metricHodgeStarAt_contraction (Nat.zero_add n) g o x b' hb']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Fintype.sum_unique, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    funext i
    exact Fin.elim0 i
  · congr 1
    funext i
    change Fin.append _ v ((finCongr (Nat.zero_add n).symm) i) = v i
    rw [show (finCongr (Nat.zero_add n).symm) i = Fin.natAdd 0 i from Fin.ext (by simp),
      Fin.append_right]

/-- The actual smooth star on functions is multiplication by oriented metric
volume, with no positive-dimensional hypothesis. -/
theorem metricHodgeStar_zero_apply {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (f : DifferentialForm I M 0) (x : M) :
    metricHodgeStar (Nat.zero_add n) g o f x = f x ![] • metricVolumeFormAt g o x :=
  metricHodgeStarAt_zero g o x (f x)

end IndexTheory

import Continuation.DiracOriginalIntegral.VolumeFormSmooth
import Continuation.DiracRawConnection.ChartBasisSupport
import Continuation.DeterminantCurvature.Tensor.Alternating.Coordinates
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Smooth scalar density of a top form

A top form has a unique scalar coefficient relative to the canonical oriented
metric volume form. The coefficient is constructed by evaluation and is smooth
because, in a tangent chart, it is a ratio of smooth coefficients with nonzero
denominator. The public object bundles the proved smoothness.
-/

open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def densityBasis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    Basis (Fin n) ℝ (TangentSpace I x) :=
  (exists_pos_metricOrthonormalBasis g o x
    (o.dimension_eq ▸ Module.finrank_pos (R := ℝ) (M := E))).choose

private theorem densityBasis_spec {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    (∀ i j, g.inner x (densityBasis g o x i) (densityBasis g o x j) =
      if i = j then 1 else 0) ∧ (densityBasis g o x).orientation = o.orientation x :=
  (exists_pos_metricOrthonormalBasis g o x
    (o.dimension_eq ▸ Module.finrank_pos (R := ℝ) (M := E))).choose_spec

private theorem volume_apply_densityBasis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    metricVolumeFormAt g o x (densityBasis g o x) = 1 :=
  metricVolumeFormAt_apply_basis g o x _ (densityBasis_spec g o x).1
    (densityBasis_spec g o x).2

private theorem volume_apply_basis_ne_zero {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) : metricVolumeFormAt g o x b ≠ 0 := by
  intro hz
  have hzero := ((metricVolumeFormAt g o x).toAlternatingMap.map_basis_eq_zero_iff b).mp hz
  have h := congrArg (fun f => f (densityBasis g o x)) hzero
  change metricVolumeFormAt g o x (densityBasis g o x) = 0 at h
  rw [volume_apply_densityBasis] at h
  exact one_ne_zero h

private def topFormDensityRaw {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M) : ℝ :=
  α x (densityBasis g o x)

private theorem eq_densityRaw_smul {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M) :
    α x = topFormDensityRaw g o α x • metricVolumeFormAt g o x := by
  let b := densityBasis g o x
  have hv : (metricVolumeFormAt g o x).toAlternatingMap = b.det := by
    rw [(metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b]
    change metricVolumeFormAt g o x b • b.det = b.det
    rw [volume_apply_densityBasis, one_smul]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [ContinuousAlternatingMap.toAlternatingMap_smul, hv,
    (α x).toAlternatingMap.eq_smul_basis_det b]
  rfl

private theorem densityRaw_unique_at {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M) (r : ℝ)
    (h : α x = r • metricVolumeFormAt g o x) : topFormDensityRaw g o α x = r := by
  have he := congrArg (fun f => f (densityBasis g o x)) h
  simpa only [topFormDensityRaw, ContinuousAlternatingMap.smul_apply,
    volume_apply_densityBasis, smul_eq_mul, mul_one] using he

private theorem densityRaw_eq_div {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    topFormDensityRaw g o α x = α x b / metricVolumeFormAt g o x b := by
  apply (eq_div_iff (volume_apply_basis_ne_zero g o x b)).mpr
  have h := congrArg (fun f => f b) (eq_densityRaw_smul g o α x)
  exact h.symm

private def densityChartCoefficient
    (α : DifferentialGeometry.DifferentialForm I M (finrank ℝ E)) (p x : M) : ℝ :=
  ((trivializationAt (E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (finrank ℝ E)) E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ)) p ⟨x, α x⟩).2)
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)

omit [Nontrivial E] in
private theorem densityChartCoefficient_contMDiffAt
    (α : DifferentialGeometry.DifferentialForm I M (finrank ℝ E)) (p : M) :
    ContMDiffAt I 𝓘(ℝ) ∞ (densityChartCoefficient α p) p := by
  let A := trivializationAt (E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (finrank ℝ E)) E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ)) p
  have hx : p ∈ A.baseSet := mem_baseSet_trivializationAt _ _ p
  have hα := (A.contMDiffAt_section_iff hx).mp (α.contMDiff p)
  exact (ContinuousAlternatingMap.apply ℝ E ℝ
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)).contMDiff.contMDiffAt.comp p hα

omit [Nontrivial E] in
private theorem densityChartCoefficient_eq
    (α : DifferentialGeometry.DifferentialForm I M (finrank ℝ E)) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    densityChartCoefficient α p x =
      α x (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx) := by
  unfold densityChartCoefficient
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  change α x (fun i => (trivializationAt E (TangentSpace I) p).symmL ℝ x
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) = _
  congr 1
  funext i
  exact (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) p hx i).symm

private theorem topFormDensityRaw_contMDiff {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) :
    ContMDiff I 𝓘(ℝ) ∞ (topFormDensityRaw g o α) := by
  have hn := o.dimension_eq
  subst n
  intro p
  let t := trivializationAt E (TangentSpace I) p
  have hp : p ∈ t.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  have hv : densityChartCoefficient (metricVolumeForm g o) p p ≠ 0 := by
    rw [densityChartCoefficient_eq _ p p hp, metricVolumeForm_apply]
    exact volume_apply_basis_ne_zero g o p _
  have hs := (densityChartCoefficient_contMDiffAt α p).div₀
    (densityChartCoefficient_contMDiffAt (metricVolumeForm g o) p) hv
  apply hs.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hp] with x hx
  change topFormDensityRaw g o α x =
    densityChartCoefficient α p x / densityChartCoefficient (metricVolumeForm g o) p x
  rw [densityChartCoefficient_eq _ p x hx, densityChartCoefficient_eq _ p x hx,
    metricVolumeForm_apply]
  exact densityRaw_eq_div g o α x _

/-- The canonical smooth scalar density of a top form relative to the oriented
metric volume form. Its smoothness is proved, not provided as input. -/
def topFormDensity {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) : C^∞⟮I, M; ℝ⟯ :=
  ⟨topFormDensityRaw g o α, topFormDensityRaw_contMDiff g o α⟩

theorem eq_topFormDensity_smul {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M) :
    α x = topFormDensity g o α x • metricVolumeFormAt g o x :=
  eq_densityRaw_smul g o α x

/-- The density is determined pointwise by its scalar multiple of metric volume. -/
theorem topFormDensity_eq_of_eq_smul {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M) (r : ℝ)
    (h : α x = r • metricVolumeFormAt g o x) : topFormDensity g o α x = r :=
  densityRaw_unique_at g o α x r h

theorem topFormDensity_unique {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (f : M → ℝ)
    (h : ∀ x, α x = f x • metricVolumeFormAt g o x) :
    (topFormDensity g o α : M → ℝ) = f := by
  funext x
  exact densityRaw_unique_at g o α x (f x) (h x)

theorem topFormDensity_apply_eq_div {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n)
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    topFormDensity g o α x = α x b / metricVolumeFormAt g o x b :=
  densityRaw_eq_div g o α x b

theorem topFormDensity_volumeForm {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) :
    topFormDensity g o (metricVolumeForm g o) = 1 := by
  ext x
  apply densityRaw_unique_at g o (metricVolumeForm g o) x 1
  rw [metricVolumeForm_apply, one_smul]

end IndexTheory

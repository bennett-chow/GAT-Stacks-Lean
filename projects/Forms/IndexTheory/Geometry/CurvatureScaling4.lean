import IndexTheory.Geometry.EulerIntegral4
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Constant metric scaling of the actual four-dimensional CGB forms

The Euler form is invariant under a constant positive scaling of the metric.
The boundary corollary applies to actual compact smooth domains and their
outward unit normals, by the already proved compact CGB identity.
-/

noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology Matrix
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

namespace IndexTheory

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The full Riemann tensor squared norm scales by the inverse square of the
metric multiplier. -/
theorem riemannNormSq_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    riemannNormSq (scaleMetric c hc g) x = c⁻¹ ^ 2 * riemannNormSq g x := by
  have hRm : metricRm04At (scaleMetric c hc g) x = c • metricRm04At g x :=
    metricRm_scale c hc g x
  unfold riemannNormSq
  rw [hRm, normSq0S_scale, normSq0S_smul]
  field_simp [ne_of_gt hc]

omit [T2Space M] in
/-- The canonical Ricci tensor squared norm has the same scaling weight. -/
theorem ricciNormSq_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    ricciNormSq (scaleMetric c hc g) x = c⁻¹ ^ 2 * ricciNormSq g x := by
  unfold ricciNormSq
  rw [metricRicciAt_scaleMetric, normSq0S_scale]

/-- The genuine Euler curvature density, with its full-tensor normalization,
has metric weight minus two. -/
theorem metricEulerDensity4_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    metricEulerDensity4 (scaleMetric c hc g) x = c⁻¹ ^ 2 * metricEulerDensity4 g x := by
  unfold metricEulerDensity4 eulerDensity4 eulerPolynomial4
  rw [riemannNormSq_scaleMetric, ricciNormSq_scaleMetric, metricScalarAt_scaleMetric]
  ring

omit [T2Space M] in
/-- In four dimensions the actual oriented metric volume form has weight two.
The proof uses its signed Gram determinant, so it does not choose a scaled
orientation or assume a volume transformation law. -/
theorem metricVolumeFormAt_scaleMetric_four (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (x : M) :
    metricVolumeFormAt (scaleMetric c hc g) o x = c ^ 2 • metricVolumeFormAt g o x := by
  classical
  obtain ⟨b, hb, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  have hgram : Matrix.of (fun i j => (scaleMetric c hc g).inner x (b i) (b j)) =
      c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp only [Matrix.of_apply, scaleMetric_inner, hb, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
  have hscaled : metricVolumeFormAt (scaleMetric c hc g) o x b = c ^ 2 := by
    rw [metricVolumeFormAt_apply_basis_eq_signed_sqrt_det, ite_eq_left hpos, one_mul,
      hgram, Matrix.det_smul, Matrix.det_one, mul_one]
    simp only [Fintype.card_fin]
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c)]
  have hbase : metricVolumeFormAt g o x b = 1 :=
    metricVolumeFormAt_apply_basis g o x b hb hpos
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (metricVolumeFormAt (scaleMetric c hc g) o x).toAlternatingMap =
    c ^ 2 • (metricVolumeFormAt g o x).toAlternatingMap
  rw [(metricVolumeFormAt (scaleMetric c hc g) o x).toAlternatingMap.eq_smul_basis_det b,
    (metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b]
  change metricVolumeFormAt (scaleMetric c hc g) o x b • b.det =
    c ^ 2 • (metricVolumeFormAt g o x b • b.det)
  rw [hscaled, hbase, one_smul]

/-- Constant positive metric scaling leaves the actual Levi-Civita Euler form
unchanged in dimension four. -/
theorem EulerForm.four_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    EulerForm.four (scaleMetric c hc g) o = EulerForm.four g o := by
  apply ContMDiffSection.ext
  intro x
  rw [EulerForm.four_apply, EulerForm.four_apply,
    EulerForm.fourAt_eq_curvatureDensity, EulerForm.fourAt_eq_curvatureDensity,
    metricEulerDensity4_scaleMetric, metricVolumeFormAt_scaleMetric_four, smul_smul]
  congr 1
  field_simp [ne_of_gt hc]

variable [SigmaCompactSpace M]

/-- The Euler integral over a measurable region is unchanged under a constant
positive scaling. This is an identity of actual Euler forms and measures. -/
theorem EulerForm.integralTopFormOn_four_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (K : Set M) (hK : @MeasurableSet M (borel M) K) :
    integralTopFormOn (scaleMetric c hc g) o (EulerForm.four (scaleMetric c hc g) o) K =
      integralTopFormOn g o (EulerForm.four g o) K := by
  rw [EulerForm.four_scaleMetric]
  exact integralTopFormOn_changeMetric g o (scaleMetric c hc g) (EulerForm.four g o) hK

end IndexTheory

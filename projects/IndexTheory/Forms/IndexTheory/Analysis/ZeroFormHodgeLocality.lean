import IndexTheory.Connection.HodgeLaplacianZeroFormConnectionBridge
import IndexTheory.Connection.ConnectionLaplacianLocality

/-! # Locality and cutoff support for the Hodge Laplacian -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The zero-form Hodge Laplacian depends only on the germ of the form. -/
theorem metricHodgeLaplacianZeroForm_congr_of_eventuallyEq
    {α β : DifferentialForm I M 0} {x : M} (h : ∀ᶠ y in 𝓝 x, α y = β y) :
    metricHodgeLaplacianZeroForm g o α x = metricHodgeLaplacianZeroForm g o β x := by
  let : FiniteDimensional ℝ (E [⋀^Fin 0]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 0)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  rw [metricHodgeLaplacianZeroForm_apply_eq_neg_rawBundleConnLap,
    metricHodgeLaplacianZeroForm_apply_eq_neg_rawBundleConnLap,
    rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 0)
      inferInstance (α.contMDiff.contMDiffAt.of_le (by simp)) h]

/-- A locally constant scalar cutoff has zero zero-form Hodge commutator. -/
theorem metricHodgeLaplacianZeroForm_cutoff_commutator_eq_zero
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 0) {x : M} {c : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, χ y = c) :
    (metricHodgeLaplacianZeroForm g o (χ • α) - χ • metricHodgeLaplacianZeroForm g o α) x = 0 := by
  have he : ∀ᶠ y in 𝓝 x, (χ • α) y = (c • α) y := by
    filter_upwards [hχ] with y hy
    change χ y • α y = c • α y
    rw [hy]
  rw [DifferentialForm.sub_apply,
    metricHodgeLaplacianZeroForm_congr_of_eventuallyEq g o he, map_smul]
  change c • metricHodgeLaplacianZeroForm g o α x +
    (-1 : ℝ) • (χ x • metricHodgeLaplacianZeroForm g o α x) = 0
  rw [(Filter.Eventually.self_of_nhds (p := fun y => χ y = c) hχ)]
  apply ContinuousAlternatingMap.ext
  intro v
  change c * _ + (-1 : ℝ) * (c * _) = 0
  ring

/-- Applying the zero-form Hodge Laplacian again preserves vanishing where the
cutoff is locally constant. -/
theorem metricHodgeLaplacianZeroForm_laplacian_cutoff_commutator_eq_zero
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 0) {x : M} {c : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, χ y = c) :
    metricHodgeLaplacianZeroForm g o
      (metricHodgeLaplacianZeroForm g o (χ • α) - χ • metricHodgeLaplacianZeroForm g o α) x = 0 := by
  have he : ∀ᶠ y in 𝓝 x,
      (metricHodgeLaplacianZeroForm g o (χ • α) - χ • metricHodgeLaplacianZeroForm g o α) y =
        (0 : DifferentialForm I M 0) y := by
    filter_upwards [hχ.eventually_nhds] with y hy
    exact metricHodgeLaplacianZeroForm_cutoff_commutator_eq_zero g o χ α hy
  rw [metricHodgeLaplacianZeroForm_congr_of_eventuallyEq g o he, map_zero]
  rfl


end IndexTheory

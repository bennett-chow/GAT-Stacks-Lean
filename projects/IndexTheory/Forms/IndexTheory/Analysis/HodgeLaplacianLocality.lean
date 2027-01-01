import IndexTheory.Connection.HodgeLaplacianOneFormConnectionBridge
import IndexTheory.Connection.ConnectionLaplacianLocality
import Mathlib.Tactic.Linter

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

/-- The one-form Hodge Laplacian depends only on the germ of the form. -/
theorem metricHodgeLaplacianOneForm_congr_of_eventuallyEq
    {α β : DifferentialForm I M 1} {x : M} (h : ∀ᶠ y in 𝓝 x, α y = β y) :
    metricHodgeLaplacianOneForm g o α x = metricHodgeLaplacianOneForm g o β x := by
  let : FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  rw [metricHodgeLaplacianOneForm_apply_eq_neg_rawBundleConnLap_sub,
    metricHodgeLaplacianOneForm_apply_eq_neg_rawBundleConnLap_sub,
    rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 1)
      inferInstance (α.contMDiff.contMDiffAt.of_le (by simp)) h, (Filter.Eventually.self_of_nhds (p := fun y => α y = β y) h)]

/-- The two-form Hodge Laplacian depends only on the germ of the form. -/
theorem metricHodgeLaplacianTwoForm_congr_of_eventuallyEq
    {α β : DifferentialForm I M 2} {x : M} (h : ∀ᶠ y in 𝓝 x, α y = β y) :
    metricHodgeLaplacianTwoForm g o α x = metricHodgeLaplacianTwoForm g o β x := by
  let : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub,
    metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub,
    rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 2)
      inferInstance (α.contMDiff.contMDiffAt.of_le (by simp)) h, (Filter.Eventually.self_of_nhds (p := fun y => α y = β y) h)]

/-- A locally constant scalar cutoff has zero one-form Hodge commutator. -/
theorem metricHodgeLaplacianOneForm_cutoff_commutator_eq_zero
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1) {x : M} {c : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, χ y = c) :
    (metricHodgeLaplacianOneForm g o (χ • α) - χ • metricHodgeLaplacianOneForm g o α) x = 0 := by
  have he : ∀ᶠ y in 𝓝 x, (χ • α) y = (c • α) y := by
    filter_upwards [hχ] with y hy
    change χ y • α y = c • α y
    rw [hy]
  rw [DifferentialForm.sub_apply,
    metricHodgeLaplacianOneForm_congr_of_eventuallyEq g o he, map_smul]
  change c • metricHodgeLaplacianOneForm g o α x +
    (-1 : ℝ) • (χ x • metricHodgeLaplacianOneForm g o α x) = 0
  rw [(Filter.Eventually.self_of_nhds (p := fun y => χ y = c) hχ)]
  apply ContinuousAlternatingMap.ext
  intro v
  change c * _ + (-1 : ℝ) * (c * _) = 0
  ring

/-- A locally constant scalar cutoff has zero two-form Hodge commutator. -/
theorem metricHodgeLaplacianTwoForm_cutoff_commutator_eq_zero
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 2) {x : M} {c : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, χ y = c) :
    (metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α) x = 0 := by
  have he : ∀ᶠ y in 𝓝 x, (χ • α) y = (c • α) y := by
    filter_upwards [hχ] with y hy
    change χ y • α y = c • α y
    rw [hy]
  rw [DifferentialForm.sub_apply,
    metricHodgeLaplacianTwoForm_congr_of_eventuallyEq g o he, map_smul]
  change c • metricHodgeLaplacianTwoForm g o α x +
    (-1 : ℝ) • (χ x • metricHodgeLaplacianTwoForm g o α x) = 0
  rw [(Filter.Eventually.self_of_nhds (p := fun y => χ y = c) hχ)]
  apply ContinuousAlternatingMap.ext
  intro v
  change c * _ + (-1 : ℝ) * (c * _) = 0
  ring

/-- Applying the one-form Hodge Laplacian again preserves vanishing where the
cutoff is locally constant. -/
theorem metricHodgeLaplacianOneForm_laplacian_cutoff_commutator_eq_zero
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1) {x : M} {c : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, χ y = c) :
    metricHodgeLaplacianOneForm g o
      (metricHodgeLaplacianOneForm g o (χ • α) - χ • metricHodgeLaplacianOneForm g o α) x = 0 := by
  have he : ∀ᶠ y in 𝓝 x,
      (metricHodgeLaplacianOneForm g o (χ • α) - χ • metricHodgeLaplacianOneForm g o α) y =
        (0 : DifferentialForm I M 1) y := by
    filter_upwards [hχ.eventually_nhds] with y hy
    exact metricHodgeLaplacianOneForm_cutoff_commutator_eq_zero g o χ α hy
  rw [metricHodgeLaplacianOneForm_congr_of_eventuallyEq g o he, map_zero]
  rfl

/-- Applying the two-form Hodge Laplacian again preserves vanishing where the
cutoff is locally constant. -/
theorem metricHodgeLaplacianTwoForm_laplacian_cutoff_commutator_eq_zero
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 2) {x : M} {c : ℝ}
    (hχ : ∀ᶠ y in 𝓝 x, χ y = c) :
    metricHodgeLaplacianTwoForm g o
      (metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α) x = 0 := by
  have he : ∀ᶠ y in 𝓝 x,
      (metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α) y =
        (0 : DifferentialForm I M 2) y := by
    filter_upwards [hχ.eventually_nhds] with y hy
    exact metricHodgeLaplacianTwoForm_cutoff_commutator_eq_zero g o χ α hy
  rw [metricHodgeLaplacianTwoForm_congr_of_eventuallyEq g o he, map_zero]
  rfl

end IndexTheory

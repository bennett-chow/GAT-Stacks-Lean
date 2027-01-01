import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Tensor.FormDimensionZero

/-! # Smoothness of the actual metric volume form, including dimension zero -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual oriented metric volume field is smooth in every finite dimension.
In dimension zero the base is discrete, so no positive-dimension auxiliary
instance is needed. The existing positive-dimensional volume form is reused. -/
theorem contMDiff_metricVolumeFormAt {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) x (metricVolumeFormAt g o x)) := by
  by_cases hd : Module.finrank ℝ E = 0
  · let : DiscreteTopology M := discreteTopology_of_model_finrank_zero (I := I) hd
    exact contMDiff_of_discreteTopology
  · let : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hd)
    have he : (fun x => TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) x (metricVolumeFormAt g o x)) =
        (fun x => TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) x (metricVolumeForm g o x)) := by
      funext x
      rw [metricVolumeForm_apply]
    rw [he]
    exact (metricVolumeForm g o).contMDiff

end IndexTheory

import DifferentialGeometry.Analysis.Elliptic.MetricExtension.PullbackGram
import DifferentialGeometry.Analysis.Elliptic.MetricExtension.GramDensity
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic

/-! Calibrate the library's finite-dimensional coordinate basis to a prescribed Euclidean disk. -/
noncomputable section
open Set Metric Manifold TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Analysis.Laplacian.MetricExtension
variable {E H F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation:max "Std" e:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ e))

/-- The standardized local coordinate disk for the fixed library choice of a real linear frame. -/
def standardizedDisk (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R : ℝ) : Opens E :=
  ⟨(toEuclidean (E := E)) ⁻¹' ball 0 R, isOpen_ball.preimage (toEuclidean (E := E)).continuous⟩

theorem chartTargetEuclid_standardizedDisk {R : ℝ} (a : standardizedDisk E R) :
    chartTargetEuclid (I := 𝓘(ℝ, E)) a = ball (0 : Std E) R := by
  rw [chartTargetEuclid, extChartAt_opens_target]
  exact image_preimage_eq (ball (0 : Std E) R) (toEuclidean (E := E)).surjective

theorem chartParameter_standardizedDisk {R : ℝ} (a : standardizedDisk E R)
    (z : Std E) (hz : z ∈ ball 0 R) :
    (((extChartAt 𝓘(ℝ, E) a).symm ((toEuclidean (E := E)).symm z) : standardizedDisk E R) : E) =
      (toEuclidean (E := E)).symm z := by
  let x : standardizedDisk E R := ⟨(toEuclidean (E := E)).symm z, by
    change toEuclidean ((toEuclidean (E := E)).symm z) ∈ ball 0 R
    simpa using hz⟩
  exact congrArg Subtype.val (extChartAt_opens_symm_apply (standardizedDisk E R) a x)

theorem gramOnEuclid_standardizedDisk_pullback {R : ℝ} (g : SmoothRiemannianMetric I M)
    (φ : Std E → M) (f : standardizedDisk E R → M)
    (hf : ContMDiff 𝓘(ℝ, E) I ∞ f) (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) I f x))
    (he : ∀ x, f x = φ (toEuclidean (x : E))) (a : standardizedDisk E R)
    {z : Std E} (hz : z ∈ ball 0 R) (i j : Fin (Module.finrank ℝ E)) :
    gramOnEuclid (g.pullback f hf hi) a i j z =
      pullbackMetricCoefficients g φ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have ht : z ∈ toEuclidean (E := E) '' interior (extChartAt 𝓘(ℝ, E) a).target := by
    rw [extChartAt_opens_target, (standardizedDisk E R).isOpen.interior_eq]
    exact ⟨(toEuclidean (E := E)).symm z, by
      change toEuclidean ((toEuclidean (E := E)).symm z) ∈ ball 0 R
      simpa using hz, (toEuclidean (E := E)).apply_symm_apply z⟩
  rw [gramOnEuclid_pullback g f hf hi a ht]
  have H : (fun w => f ((extChartAt 𝓘(ℝ, E) a).symm ((toEuclidean (E := E)).symm w)))
      =ᶠ[𝓝 z] φ := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    rw [he, chartParameter_standardizedDisk a w hw, ContinuousLinearEquiv.apply_symm_apply]
  have hd := H.mfderiv_eq (I := 𝓘(ℝ, Std E)) (I' := I)
  let u (w : Std E) := f ((extChartAt 𝓘(ℝ, E) a).symm ((toEuclidean (E := E)).symm w))
  change (g.inner (u z) : F →L[ℝ] F →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, Std E) I u z _)
    (mfderiv 𝓘(ℝ, Std E) I u z _) = _
  have hD : mfderiv 𝓘(ℝ, Std E) I u z = mfderiv 𝓘(ℝ, Std E) I φ z := hd
  rw [hD, show u z = φ z from H.self_of_nhds]
  rfl

end DifferentialGeometry

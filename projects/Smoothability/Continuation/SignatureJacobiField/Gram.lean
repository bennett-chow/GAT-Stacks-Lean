import Continuation.SignatureJacobiField.Differential
import Continuation.SignatureNormalDensity.Smooth

/-! The original normal Gram matrix is the Gram matrix of the actual exponential differential. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential NormalCoordinates DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

private theorem original_chart_differential
    (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : v ∈ (expMapDiffeo g p).source) (w : E) :
    (mfderiv 𝓘(ℝ, E) I (expMapDiffeo g p) v w : E) =
      mfderiv 𝓘(ℝ, E) I
        (fun u : E => expMap g p (show TangentSpace I p from u)) v w := by
  have h : (expMapDiffeo g p : E → M) =ᶠ[𝓝 v]
      (fun u : E => expMap g p (show TangentSpace I p from u)) := by
    filter_upwards [(expMapDiffeo g p).open_source.mem_nhds hv] with u hu
    exact expMapDiffeo_apply_eq g p hu
  exact congrArg (fun L : E →L[ℝ] E => L w) h.mfderiv_eq

theorem normalGram_zero
    (g : SmoothRiemannianMetric I M) (p : M) (i j : Fin (Module.finrank ℝ E)) :
    normalGramMatrix g p 0 i j = g.inner p (chartModelBasis E i) (chartModelBasis E j) := by
  have hD (w : E) : (mfderiv 𝓘(ℝ, E) I (expMapDiffeo g p) 0 w : E) = w :=
    (original_chart_differential g p (zero_mem_expMapDiffeo_source g p) w).trans
      (mfderiv_expMap_zero_apply g p w)
  rw [normalGram_apply]
  change g.inner (expMapDiffeo g p 0)
    (mfderiv 𝓘(ℝ, E) I (expMapDiffeo g p) 0 (chartModelBasis E i) : E)
    (mfderiv 𝓘(ℝ, E) I (expMapDiffeo g p) 0 (chartModelBasis E j) : E) = _
  rw [hD, hD, expMapDiffeo_zero]

/-- On the original normal ball the chosen normal Gram matrix is the actual radial Jacobi Gram. -/
theorem normalGram_radial
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hx : ‖x‖ < expMapC2Radius g p) (i j : Fin (Module.finrank ℝ E)) :
    normalGramMatrix g p x i j = g.inner (radialCurve g p x 1)
      (radialJacobiField g p x (chartModelBasis E i) 1)
      (radialJacobiField g p x (chartModelBasis E j) 1) := by
  have hs := mem_expMapDiffeo_source_of_norm_lt_radius g p hx
  have hd := mem_expDomain_of_norm_lt_radius g p hx
  have hD (w : E) : (mfderiv 𝓘(ℝ, E) I (expMapDiffeo g p) x w : E) =
      radialJacobiField g p x w 1 :=
    (original_chart_differential g p hs w).trans (radialJacobiField_one g p x w hd).symm
  rw [normalGram_apply]
  change g.inner (expMapDiffeo g p x)
    (mfderiv 𝓘(ℝ, E) I (expMapDiffeo g p) x (chartModelBasis E i) : E)
    (mfderiv 𝓘(ℝ, E) I (expMapDiffeo g p) x (chartModelBasis E j) : E) = _
  rw [hD, hD, expMapDiffeo_apply_eq g p hs, radialCurve_one]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

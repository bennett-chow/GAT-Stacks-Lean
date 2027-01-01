import Continuation.SignatureNormalDensity.All
import Continuation.DiracNormalDensity.NormalizedDensity

/-! Consumers retain the original chart, basis, density normalization and radial coefficient. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian
open NormalCoordinates VolumeComparison Variation
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

example (g : SmoothRiemannianMetric I M) (p : M) (v : E) :
    normalJacobian g p v = normalizedParamDensity g (expMapDiffeo g p) v := rfl

example (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : v ∈ (expMapDiffeo g p).source) :
    (Real.sqrt (normalJacobian g p v))⁻¹ ≠ 0 ∧
      normalChartDensity g p v = normalJacobian g p v * normalChartDensity g p 0 := by
  refine ⟨inv_ne_zero (Real.sqrt_ne_zero'.mpr (normalJacobian_pos g p hv)), ?_⟩
  exact (div_mul_cancel₀ _ (paramDensity_pos g (expMapDiffeo g p)
    (zero_mem_expMapDiffeo_source g p)).ne').symm

example (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : ‖v‖ < expMapC2Radius g p) :
    normalChartAt g p (Exponential.expMap g p (show TangentSpace I p from v)) = v ∧
      ContMDiffAt I 𝓘(ℝ, E) ∞ (normalChartAt g p)
        (Exponential.expMap g p (show TangentSpace I p from v)) := by
  have hs := mem_expMapDiffeo_source_of_norm_lt_radius g p hv
  refine ⟨?_, normal_chart_at_cont_mdiff_at_infty g p hv⟩
  rw [← expMapDiffeo_apply_eq g p hs]
  exact (expMapDiffeo g p).left_inv hs

variable [T2Space M]
example (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (ha : a ≠ 0) :
    IndexTheory.radialHeatLeadingSection g p a p ≠ 0 := by
  rwa [IndexTheory.radialHeatLeadingSection_center]

example (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ (k : ℕ) (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ),
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, IndexTheory.radialHeatLeadingSection g p a y⟩ :
            TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) U := by
  obtain ⟨U, ho, hp, _, h⟩ := IndexTheory.radialHeatLeadingSection_contMDiffOn g p
  exact ⟨U, ho, hp, h⟩
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p v : Fin 0 → ℝ) : normalJacobian g p v = 1 := by
  simp [normalJacobian, normalChartDensity, paramDensity]

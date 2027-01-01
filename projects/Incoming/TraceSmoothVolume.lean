/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the smooth volumes on the resolution.
-/
import TraceError
import GivenSpeed

/-! # The same terminal scalar in every smooth volume

Use boundedness of the ratio of two smooth volume elements on the
compact resolution. The bound is independent of time.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Any two smooth volumes on this compact manifold are comparable. -/
theorem resolution_volume_bound (h k : SmoothRiemannianMetric II Y) :
    ∃ C : ℝ, riemannianVolumeMeasure II Y k ≤
      ENNReal.ofReal C • riemannianVolumeMeasure II Y h := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (riemannianVolumeDensity_contMDiff h k).continuous.continuousOn
  refine ⟨C, ?_⟩
  rw [riemannianVolumeMeasure_eq_withDensity h k, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal ?_)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC y (mem_univ _))

/-- Transfer a limit of nonnegative integrals, requiring genuine
integrability near the terminal time in the first volume. -/
theorem resolution_integral_limit (h k : SmoothRiemannianMetric II Y)
    {F : ℝ → Y → ℝ} {T : ℝ} (hF : ∀ s y, 0 ≤ F s y)
    (hi : ∀ᶠ s in 𝓝[<] T, Integrable (F s) (riemannianVolumeMeasure II Y h))
    (ht : Tendsto (fun s => ∫ y, F s y ∂riemannianVolumeMeasure II Y h) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun s => ∫ y, F s y ∂riemannianVolumeMeasure II Y k) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨C, hC⟩ := resolution_volume_bound h k
  let c := ENNReal.ofReal C
  have htop : Tendsto (fun s => c.toReal * ∫ y, F s y ∂riemannianVolumeMeasure II Y h)
      (𝓝[<] T) (𝓝 0) := by simpa using ht.const_mul c.toReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun s => integral_nonneg (hF s)) ?_
  filter_upwards [hi] with s hs
  have hle := integral_mono_measure hC (ae_of_all _ (hF s)) (hs.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, smul_eq_mul] at hle

end MMPCheck
end

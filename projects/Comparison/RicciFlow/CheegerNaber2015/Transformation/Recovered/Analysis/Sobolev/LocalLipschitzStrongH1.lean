/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.CompactLipschitzStrongH1
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.LpVariance
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.CompactLipschitzProduct

/-! Strong smooth approximation of intrinsic Lipschitz functions on compact subsets. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A possibly unbounded intrinsic Lipschitz function admits compact smooth
approximants converging in scalar and actual gradient L2 on every compact subset. -/
theorem exists_local_smooth_strongH1_approx_of_lipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {K : Set M} (hK : IsCompact K) :
    ∃ F : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n)) ∧
      (∀ n, HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2
        ((riemannianVolumeMeasure I M g).restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
        (gradFun g (F n) x - gradFun g f x) (gradFun g (F n) x - gradFun g f x))) 2
        ((riemannianVolumeMeasure I M g).restrict K)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨χ, hχ, hχc, hχone⟩ := Analysis.exists_bump_nhds (I := I) hK
  obtain ⟨C, hC, hχfc⟩ := exists_intrinsic_lipschitz_compact_mul g hχ hχc hf
  obtain ⟨F, hF, hc, hs, hg⟩ := exists_smooth_strongH1_approx_of_compact_lipschitz
    g hC hχfc
  have heq (x : M) (hx : x ∈ K) : (fun y => χ y * f y) =ᶠ[𝓝 x] f := by
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change χ y = 1 at hy
    rw [hy, one_mul]
  have hgrad (x : M) (hx : x ∈ K) :
      gradFun g (fun y => χ y * f y) x = gradFun g f x := by
    simp only [gradFun_def, (heq x hx).mfderiv_eq]
    rfl
  have hμ : μ.restrict K ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using μ.restrict_le_self
  have hsK := tendsto_eLpNorm_zero_of_measure_le_smul (by norm_num) hμ hs
  have hgK := tendsto_eLpNorm_zero_of_measure_le_smul (by norm_num) hμ hg
  refine ⟨F, hF, hc, ?_, ?_⟩
  · convert hsK using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with x hx
    have hval : χ x * f x = f x := (heq x hx).self_of_nhds
    rw [hval]
  · convert hgK using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with x hx
    rw [hgrad x hx]
end DifferentialGeometry

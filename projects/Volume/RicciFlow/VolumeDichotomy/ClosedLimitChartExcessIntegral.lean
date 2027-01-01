/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineSignedTestIntegral
import RicciFlow.VolumeDichotomy.ClosedWeightedChartExcessTransport
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Topology.LocallyUniformConvergence

/-! # Evaluating a finite chart partition against the native excess integral -/
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- A chart weight integrates the intrinsic excess of a pulled-back smooth
test exactly against the zero-extended weight on the target manifold. -/
theorem closedChart_weighted_excess_on_limit_slice
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 d) M)
    (e : M → N) (he : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ e) (hi : Injective e)
    (hg : localPullMetric G e he = g) (w : M → ℝ) (u : N → ℝ)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (L : ℝ) :
    let excess a := max (Real.sqrt a - L) 0
    (∫ x, w x * excess (normGradSqFun g (u ∘ e) x) ∂riemannianVolumeMeasure (𝓡 d) M g) =
      ∫ y, e.extend w 0 y * excess (normGradSqFun G u y) ∂riemannianVolumeMeasure 𝓘(ℝ, E) N G := by
  intro excess
  let : BorelSpace M := ⟨rfl⟩
  let : BorelSpace N := ⟨rfl⟩
  let W y := e.extend w 0 y * excess (normGradSqFun G u y)
  have van (y : N) (out : y ∉ range e) : W y = 0 := by
    change e.extend w 0 y * _ = 0
    rw [extend_apply' _ (0 : N → ℝ) _ out, Pi.zero_apply,zero_mul]
  have emb := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    he.contMDiff.continuous hi he.isOpenMap).measurableEmbedding
  have push := riemannianVolumeMeasure_map_restrict_of_injective_local_isometry
    g G e he hi (fun x v z => hg ▸ localPullMetric_inner G e he x v z) univ
  rw [Measure.restrict_univ,image_univ] at push
  change _ = ∫ y, W y ∂riemannianVolumeMeasure 𝓘(ℝ, E) N G
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero van,← push,emb.integral_map]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change w x * _ = e.extend w 0 (e x) * _
  rw [hi.extend_apply,← hg,normGradSqFun_localPull G e he u x (hu.mdifferentiableAt (by simp))]

/-- Weights need sum to one only where the observable is nonzero. This gives
the global integral as the sum of its chart integrals. -/
theorem closedSlice_integral_of_limit_chart_partition {X J : Type*} [MeasurableSpace X] [Fintype J]
    (μ : Measure X) (w : J → X → ℝ) (u : X → ℝ) (L : J → ℝ)
    (pieces : ∀ j, Integrable (fun x => w j x * u x) μ)
    (vals : ∀ j, L j = ∫ x, w j x * u x ∂μ)
    (cover : ∀ y ∈ support u, ∑ j, w j y = 1) : ∑ j, L j = ∫ y, u y ∂μ := by
  classical
  simp_rw [vals]
  rw [← integral_finsetSum _ fun j _ => pieces j]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change (∑ j, w j x * u x) = u x
  rw [← Finset.sum_mul]
  by_cases zero : u x = 0
  · rw [zero,mul_zero]
  · rw [cover x zero,one_mul]

end RicciFlow.VolumeDichotomy

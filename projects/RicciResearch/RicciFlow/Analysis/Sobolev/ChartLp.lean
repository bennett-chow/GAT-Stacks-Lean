/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMul
import DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.HigherOrder
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.MulLp

/-! # Chart Sobolev regularity of canonical L2 representatives -/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Chart Sobolev membership is unchanged by almost-everywhere equality of
measurable representatives for the actual Riemannian measure. -/
theorem memWkpChart_congr_ae (g : SmoothRiemannianMetric I M)
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {u v : M → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (he : u =ᵐ[riemannianVolumeMeasure I M g] v) :
    MemWkpChart (I := I) k p u ↔ MemWkpChart (I := I) k p v :=
  MemWkpChart_congr_chartPushed_ae hp
    (fun α => chartPushed_aeEq_of_ae_eq_riemannianMeasure g α hu hv he)

/-- A smooth scalar's L2 representative belongs to every chart Sobolev space. -/
theorem memWkpChart_smoothToLp (g : SmoothRiemannianMetric I M)
    (u : SmoothScalar g) (k : ℕ) :
    MemWkpChart (I := I) k 2 (smoothToLp g u : M → ℝ) := by
  apply (memWkpChart_congr_ae g (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Lp.stronglyMeasurable _).measurable u.smooth.continuous.measurable
    (MemLp.coeFn_toLp u.memLp_two)).mpr
  exact memWkpChart_of_contMDiff_k (by norm_num) k u.smooth

/-- Bounded smooth multiplication on L2 preserves each chart Sobolev order. -/
theorem memWkpChart_smoothMulLp (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) {k : ℕ}
    (hu : MemWkpChart (I := I) k 2 (u : M → ℝ)) :
    MemWkpChart (I := I) k 2 (smoothMulLp g φ u : M → ℝ) := by
  apply (memWkpChart_congr_ae g (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Lp.stronglyMeasurable _).measurable
    (φ.contMDiff.continuous.measurable.mul (Lp.stronglyMeasurable u).measurable)
    (smoothMulLp_apply_coeFn g φ u)).mpr
  exact MemWkpChart_smooth_mul (by norm_num) φ hu

/-- Sobolev regularity is preserved by addition in L2, including its choice of representative. -/
theorem memWkpChart_lp_add (g : SmoothRiemannianMetric I M)
    (u v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) {k : ℕ}
    (hu : MemWkpChart (I := I) k 2 (u : M → ℝ))
    (hv : MemWkpChart (I := I) k 2 (v : M → ℝ)) :
    MemWkpChart (I := I) k 2 (u + v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) := by
  apply (memWkpChart_congr_ae g (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Lp.stronglyMeasurable _).measurable
    ((Lp.stronglyMeasurable u).measurable.add (Lp.stronglyMeasurable v).measurable)
    (Lp.coeFn_add u v)).mpr
  exact MemWkpChart_add (by norm_num) hu hv

end RicciFlow.Analysis

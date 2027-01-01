/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatChartSmooth
import RicciFlow.VolumeDichotomy.ClosedRegularityCanonicalCoordinate

/-! # Compact approximation of the original test from local a.e. heat representatives -/
noncomputable section
open Set Function MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local smooth a.e. representatives of the coordinate on its strict test
slab suffice for the manuscript's actual compact approximation interface.
Separate continuity, the support and the full kernel error are all derived. -/
theorem SingleHeatCoordinateTest.compact_approximation_of_local_ae_representatives
    [MeasurableSpace E] (ν : Measure E) [ν.IsOpenPosMeasure] [SFinite ν]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (hdim : Module.finrank ℝ E = 4)
    (κ : Kernel ℝ M) [IsMarkovKernel κ] {ε r : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r Y)
    (hrep : HasLocalSmoothHeatRepresentatives ν (Ioo (-ε⁻¹) (-ε))
      (fun t x => r⁻¹ * Y (t / ((r ^ 2)⁻¹)) x)) : hY.HasInteriorCompactApproximation := by
  let q := (r ^ 2)⁻¹
  let u := fun t x => r⁻¹ * Y (t/q) x
  let J := Ioo (-ε⁻¹) (-ε)
  have hu (t : ℝ) (ht : t ∈ J) : Continuous (u t) := by
    have hj : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
      rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right ht.1.le (sq_nonneg _),
        mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg _)⟩
    exact continuous_const.mul (hY.spatial_smooth _ hj).continuous
  have ht (x : M) : ContinuousOn (fun t => u t x) J :=
    fun t h => (((hY.unit_tests.1 t (Ioo_subset_Icc_self h)).2 x).1).continuousAt.continuousWithinAt
  have hs := contMDiffOn_of_local_ae_heat_representatives ν u hu ht hrep
  intro a b hab hband
  exact hY.exists_compact_unit_approximation_of_joint_smooth hdim κ hab hband J isOpen_Ioo hband hs

end RicciFlow.VolumeDichotomy

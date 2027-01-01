/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Proposition22RankOne
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLaplacian
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # The scalar Laplacian limit in the proof of the §3 high-power estimate -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
namespace RicciFlow.VolumeDichotomy

/-- The scalar Laplacian is bounded by a dimensional multiple of the second curvature derivative. -/
theorem abs_scalarLaplacian_le_curvDerivNorm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    |laplacian (LeviCivita g) g (metricScalarAt g) x| ≤
      (Module.finrank ℝ E : ℝ) ^ 6 * curvDerivNorm 2 g x := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let S := SolutionOn.const g scalarScaleTimeInterval
  have h := Perelman.CanonicalNeighborhood.abs_laplacian_scalar_le_second_curvature S 0 x
  rw [← curvNormSq_eq S 2 0 x] at h
  exact h

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- At the centers of the full four-dimensional zero-AVR sequence converging to a rank-one
sectional operator, the normalized absolute scalar Laplacian of §3 tends to zero. -/
theorem rank_one_abs_scalar_laplacian_ratio_tendsto_zero_of_zero_avr
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A)) (hrank : A.rank = 1)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    Tendsto (fun n => |laplacian (LeviCivita g) g (metricScalarAt g) (v n).center| /
      metricScalarAt g (v n).center ^ 2) atTop (𝓝 0) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hdecay := (rank_one_derivatives_of_zero_avr W hdim hzero κ hcompare hreg hexclude
    hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hrank hf hq).2.2
  have hjet : Tendsto (fun n => curvDerivNorm 2 g (v n).center /
      metricScalarAt g (v n).center ^ 2) atTop (𝓝 0) := by
    convert hdecay.1 2 (by decide) using 1
    funext n
    norm_num [Real.rpow_neg (v n).scalar_pos.le, div_eq_inv_mul]
  let C := (Module.finrank ℝ E : ℝ) ^ 6
  apply squeeze_zero (fun n => div_nonneg (abs_nonneg _) (sq_nonneg _))
    (g := fun n => C * (curvDerivNorm 2 g (v n).center / metricScalarAt g (v n).center ^ 2))
  · intro n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (abs_scalarLaplacian_le_curvDerivNorm g _) (sq_nonneg _)
  · simpa using hjet.const_mul C

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Proposition22RankOne
import DifferentialGeometry.Geometry.Curvature.ScalarGradientNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # The scalar-gradient limit in the proof of the §3 high-power estimate -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.VolumeDichotomy

/-- Contracting the first curvature derivative transfers its scalar-normalized
decay to the squared scalar-gradient ratio along the same sequence. -/
theorem scalarGradientRatio_tendsto_zero_of_curvDerivNorm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : ℕ → M)
    (hpos : ∀ i, 0 < metricScalarAt g (x i))
    (hjet : Tendsto (fun i => metricScalarAt g (x i) ^ (-(3 / 2 : ℝ)) *
      curvDerivNorm 1 g (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => normGradSqFun g (metricScalarAt g) (x i) / metricScalarAt g (x i) ^ 3)
      atTop (𝓝 0) := by
  let C := (Module.finrank ℝ E : ℝ) ^ 6
  apply squeeze_zero (fun i => div_nonneg (normGradSqFun_nonneg _ _ _) (pow_nonneg (hpos i).le 3))
    (g := fun i => C * (metricScalarAt g (x i) ^ (-(3 / 2 : ℝ)) * curvDerivNorm 1 g (x i)) ^ 2)
  · intro i
    let Q := metricScalarAt g (x i)
    have hQ : 0 < Q := hpos i
    have hs : (Q ^ (-(3 / 2 : ℝ))) ^ 2 = (Q ^ 3)⁻¹ := by
      rw [← Real.rpow_mul_natCast hQ.le]
      norm_num [Real.rpow_neg hQ.le]
    have hnorm : curvDerivNorm 1 g (x i) ^ 2 =
        normSq0S g (x i) 5 (iterCov g 4 (metricRm04 g) 1 (x i)) := by
      rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq,
        Real.sq_sqrt (normSq0S_nonneg _ _ _ _)]
    have h := scalar_gradient_normSq_le_nablaRm g (x i)
    change normGradSqFun g (metricScalarAt g) (x i) / Q ^ 3 ≤
      C * (Q ^ (-(3 / 2 : ℝ)) * curvDerivNorm 1 g (x i)) ^ 2
    rw [mul_pow, hs, hnorm, mul_left_comm C, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right h (pow_nonneg hQ.le 3)
  · simpa using (hjet.pow 2).const_mul C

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

/-- On the original four-dimensional zero-AVR sequence converging to a rank-one
sectional operator, the quantity G = |∇S|²/S³ of §3 tends to zero. -/
theorem rank_one_scalar_gradient_ratio_tendsto_zero_of_zero_avr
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
    Tendsto (fun n => normGradSqFun g (metricScalarAt g) (v n).center /
      metricScalarAt g (v n).center ^ 3) atTop (𝓝 0) := by
  apply scalarGradientRatio_tendsto_zero_of_curvDerivNorm g (fun n => (v n).center)
    (fun n => (v n).scalar_pos)
  have hdecay := (rank_one_derivatives_of_zero_avr W hdim hzero κ hcompare hreg hexclude
    hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hrank hf hq).2.2
  convert hdecay.1 1 le_rfl using 1
  norm_num

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.NormalizedCylinderJets
import RicciFlow.VolumeDichotomy.RankOneScalarLaplacian
import DifferentialGeometry.Geometry.Curvature.ScalarGradientNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # Uniform scalar-gradient and scalar Laplacian estimates near the cylindrical orbit -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.VolumeDichotomy

/-- At a point with positive scalar curvature, a normalized first curvature derivative
bounds the scale-invariant squared scalar-gradient ratio. -/
theorem scalarGradientRatio_le_normalized_curvDerivNorm_sq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) (hS : 0 < metricScalarAt g x) :
    normGradSqFun g (metricScalarAt g) x / metricScalarAt g x ^ 3 ≤
      (Module.finrank ℝ E : ℝ) ^ 6 *
        (metricScalarAt g x ^ (-(3 / 2 : ℝ)) * curvDerivNorm 1 g x) ^ 2 := by
  have hscale : (metricScalarAt g x ^ (-(3 / 2 : ℝ))) ^ 2 = (metricScalarAt g x ^ 3)⁻¹ := by
    rw [← Real.rpow_mul_natCast hS.le]
    norm_num [Real.rpow_neg hS.le]
  rw [mul_pow, hscale, mul_left_comm ((Module.finrank ℝ E : ℝ) ^ 6), ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hS.le 3)
  rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq,
    Real.sq_sqrt (normSq0S_nonneg _ _ _ _)]
  exact scalar_gradient_normSq_le_nablaRm g x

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

/-- For each tolerance, one open neighborhood of the entire normalized cylindrical orbit
and one pair of end cutoffs control both scalar derivative ratios in §3. -/
theorem uniform_scalar_derivative_ratios_near_normalized_cylinder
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
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen U ∧ normalizedCylinderSectionalMatrices ⊆ U ∧
      ∃ F₀ : ℝ, 0 < F₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : ScalarSectionalFrame g f,
        F₀ ≤ f v.center → metricScalarAt g v.center / f v.center ≤ ρ → v.matrix ∈ U →
          normGradSqFun g (metricScalarAt g) v.center / metricScalarAt g v.center ^ 3 < ε ∧
          |laplacian (LeviCivita g) g (metricScalarAt g) v.center| /
            metricScalarAt g v.center ^ 2 < ε := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let C := (Module.finrank ℝ E : ℝ) ^ 6
  have hC : 0 < C := by simp [C, hdim]
  -- Below one, squaring the normalized first derivative can only decrease it.
  let δ := min 1 (ε / C)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hC)
  have orders : ∀ j ∈ ({1, 2} : Finset ℕ), 1 ≤ j := by decide
  obtain ⟨U, hU, horbit, F₀, hF₀, ρ, hρ, hjets⟩ :=
    uniform_jets_near_normalized_cylinder W hdim hzero κ hcompare hreg hexclude hvol
      hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV {1, 2} orders hδ
  refine ⟨U, hU, horbit, F₀, hF₀, ρ, hρ, ?_⟩
  intro v hf hq hUmem
  have hj := (hjets v hf hq hUmem).1
  let S := metricScalarAt g v.center
  let a := S ^ (-(3 / 2 : ℝ)) * curvDerivNorm 1 g v.center
  have ha : a < δ := by
    convert hj 1 (by decide) using 1
    norm_num [a, S]
  have ha₀ : 0 ≤ a := mul_nonneg (Real.rpow_nonneg v.scalar_pos.le _) (Real.sqrt_nonneg _)
  have ha₂ : a ^ 2 ≤ a := by
    rw [sq]
    exact mul_le_of_le_one_right ha₀ (ha.le.trans (min_le_left _ _))
  have hb : curvDerivNorm 2 g v.center / S ^ 2 < δ := by
    convert hj 2 (by decide) using 1
    norm_num [S, Real.rpow_neg v.scalar_pos.le, div_eq_inv_mul]
  have hsmall {b : ℝ} (h : b < δ) : C * b < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (h.trans_le (min_le_right _ _))
  constructor
  · exact (scalarGradientRatio_le_normalized_curvDerivNorm_sq g _ v.scalar_pos).trans_lt
      (hsmall (ha₂.trans_lt ha))
  · apply lt_of_le_of_lt _ (hsmall hb)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (abs_scalarLaplacian_le_curvDerivNorm g _) (sq_nonneg _)

end RicciFlow.VolumeDichotomy

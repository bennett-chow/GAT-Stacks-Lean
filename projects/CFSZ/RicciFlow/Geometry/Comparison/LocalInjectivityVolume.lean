/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.LocalVolume

/-!
# A volume/injectivity adapter with only local Ricci bounds

The upstream convenient `intrInj_ge_vol_of_ball` asks for a global Ricci lower bound.
Point-selected CFSZ balls do not provide one. This adapter uses the underlying local theorem,
constructing the local exponential-map hypothesis from the curvature and Jacobi error bounds.
All radii remain explicit, so a single radius chosen from dimension and curvature works along
the whole sequence. Compactness is needed only for the indicated closed ball.
-/

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open Bundle Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private local instance localVolumeMeasurableE : MeasurableSpace E := borel E
private local instance localVolumeBorelE : BorelSpace E := ⟨rfl⟩

/-- Local curvature, local Ricci, and local volume suffice for the injectivity lower bound. -/
theorem intrInj_ge_vol_of_ball_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {K ρ R r₀ s q : ℝ} {v : ENNReal}
    (hK : 0 < K) (hR : 0 < R) (hRρ : R ≤ ρ)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal ρ →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    (herror : ∀ a : ℝ, 0 ≤ a → a ≤ R →
      gronwallBound 0 (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * a ^ 2) 1)
        (Real.sqrt (Module.finrank ℝ E : ℝ) * K * a ^ 2) 1 ≤ 1 / 4)
    (hr₀ : 0 < r₀) (hs : 0 < s)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    (hq : 0 ≤ q)
    (hRic : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal ρ →
      ∀ w : TangentSpace I y,
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y w w ≤
          ricciTensor (I := I) g y w w)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal s)))
    (hvol : v ≤ riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}) :
    ENNReal.ofReal (r₀ / 2) * v /
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ *
          ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s) +
        (volume : Measure E).toSphere Set.univ *
          ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r₀ + s))) ≤
        intrinsicInjRadius (I := I) g hEnorm p := by
  have hball : ∀ y : M, y ∈ Metric.eball p (ENNReal.ofReal (3 * R / 4)) →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K := by
    intro y hy
    apply hRm
    change edist y p < ENNReal.ofReal (3 * R / 4) at hy
    rw [edist_comm, IsRiemannianManifold.out (I := I) p y] at hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  refine intrInj_ge_vol_of_local_ball (I := I) g hEnorm p hK hR hRpi hball
    (intrinsicFrame_localOn_of_local_curvature (I := I) g hEnorm p hK.le hRρ hRm herror)
    hr₀ hs hfit hquarter hq ?_ hcpt hvol
  intro y hy w
  exact hRic y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))) w

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedLimitPoleRegularity
import RicciFlow.VolumeDichotomy.NiScalarLowerBound
import RicciFlow.VolumeDichotomy.ShrinkerVolumeDecay
import RicciFlow.VolumeDichotomy.ShrinkerWeightedVolumeRatio
import RicciFlow.VolumeDichotomy.CarrilloNiWeightedBalls
import RicciFlow.VolumeDichotomy.CarrilloNiNormalization

/-! Carrillo--Ni's four-dimensional volume decay, assembled from the geometric
scalar bound, the critical potential-weight estimate, dominated convergence,
and constant metric scaling. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- NonGaussian normalized four-dimensional shrinkers with nonnegative Ricci tensor
have zero asymptotic volume ratio for their actual intrinsic balls. -/
theorem normalizedGradientRicciSoliton_zeroAVR_of_ricci_nonneg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hdim : Module.finrank ℝ E = 4) (h : normalizedGradientRicciSoliton g f)
    (hRic : ∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    (hnot : ¬ isGaussianGradientRicciSoliton (E := E) g f 1) (o : M) :
    Tendsto (fun R : ℝ => riemannianVolumeMeasure I M g (riemannianBallOf g o R) /
      ENNReal.ofReal (R ^ Module.finrank ℝ E)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hS⟩ := normalizedGradientRicciSoliton_scalar_uniform_pos_of_ricci_nonneg
    h hRic hnot
  apply normalizedGradientRicciSoliton_zeroAVR_of_integrable_potential_weight h hdim
  apply normalizedGradientRicciSoliton_weight_integrable_of_sublevel_bound h
  exact normalizedGradientRicciSoliton_uniform_weight_integral_bound hdim h hδ hS

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Carrillo--Ni's full positive-normalization four-dimensional contract. -/
theorem carrilloNiFourDimensional : CarrilloNiFourDimensionalStatement.{u} := by
  intro P f σ hconn
  let := hconn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  exact carrilloNiShrinkerZeroAVRStatement_of_normalized
    (fun g f hn hRic hnot o =>
      normalizedGradientRicciSoliton_zeroAVR_of_ricci_nonneg hdim hn hRic hnot o)
    P.metric f σ hconn

end RicciFlow.VolumeDichotomy

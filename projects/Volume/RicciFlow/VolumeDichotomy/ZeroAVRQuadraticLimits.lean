/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CurvatureQuadraticLimits

/-! # Nonnegative limits on bounded arbitrary bivector probes -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positivity at the distinguished center of the local product is a statement
about the entire four-dimensional curvature operator. -/
theorem HasNonnegativeThreeFactorPatch.center_nonnegative
    {hn : normalizedGradientRicciSoliton g f} {x : ℕ → M}
    {hx : ∀ n, 0 < metricScalarAt g (x n)} {h r R : ℝ} {hab : -h ≤ h}
    {c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hx n)) x (-h) h hab r R}
    {L : CenteredPotentialLine hn c} (hp : HasNonnegativeThreeFactorPatch hn c L) :
    metricAlgebraicCurvatureTensorAt (c.flow.base.metric 0) c.domain.basepoint ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  obtain ⟨_,a,ha,_,K,O,p,z,φ,_,F,_,hc,_,_,hcone⟩ := hp
  rw [← hc]
  exact hcone 0 ha (p,z)

/-- For every escaping zero-AVR sequence, a converging evaluation of the
scalar-normalized four-dimensional operator on bounded bivectors has
nonnegative limit. No subsequence, eigenbasis, or convergence of the
moving tangent vectors is required as input. -/
theorem zero_avr_curvature_quadratic_limit_nonnegative
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcomparison : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (x : ℕ → M) (hx : ∀ n, 0 < metricScalarAt g (x n))
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {d : ℕ} (A : Fin d → ℝ) (v w : (n : ℕ) → Fin d → TangentSpace 𝓘(ℝ, E) (x n))
    {B D : ℝ}
    (hb : ∀ᶠ n in atTop, let G := scaleMetric _ (hx n) g
      ∀ i, G.inner (x n) (v n i) (v n i) ≤ B ∧ G.inner (x n) (w n i) (w n i) ≤ B)
    (hl : Tendsto (fun n => algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt (scaleMetric _ (hx n) g) (x n)) A (v n) (w n))
      atTop (𝓝 D)) : 0 ≤ D := by
  obtain ⟨m,hm,hfloor,h,r,R,hh,_,_,_,c,L,hpatch⟩ := exists_nonnegativeThreeFactorPatch_of_zero_avr
    hn hdim hzero κ hcomparison hreg hexclude hvol x hf hq
  apply c.quadratic_limit_nonneg (s := 0) ⟨by linarith,hh.le⟩ hpatch.center_nonnegative A v w
  · simpa only [scalarBlowupMetric,zero_div,scalarCanonicalMetric,
      canonicalMetricFamily_zero] using hb
  · simpa only [scalarBlowupMetric,zero_div,scalarCanonicalMetric,
      canonicalMetricFamily_zero] using hl

end RicciFlow.VolumeDichotomy


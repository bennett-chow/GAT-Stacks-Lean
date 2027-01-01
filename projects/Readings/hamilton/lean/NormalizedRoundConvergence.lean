/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalPointedFlowLimit
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Compactness.SmoothFlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Evaluation
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.ClosedInterval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowTimeJets
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SameManifoldWindowCompactness
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BonnetMyers
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactGlobalization
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Mathlib.Algebra.QuadraticDiscriminant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.Solution
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Endpoint
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import Mathlib.Analysis.Calculus.MeanValue
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Geometry.Connection.MetricTrace.Iterated
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Trace
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.CompleteGlobal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PathLength
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Diameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Tensor.BilinearForm.Coordinates
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import DifferentialGeometry.Geometry.Coordinates.Frame.ChangeOfBasis
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointRiemannNorm
import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.MetricDerivative
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.TimeRegularity
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.ComponentSubsequence
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
import DifferentialGeometry.Analysis.Parabolic.Energy.Continuity
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Topology.Manifold.SphereDirection
import DifferentialGeometry.Geometry.Metric.LinearAlgebra.NormalFixedVector
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetric
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectional
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetricDescent
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering
import DifferentialGeometry.Topology.Manifold.Diffeomorph.Preimage
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Extinction
import Mathlib.Topology.Order.ProjIcc
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Compact
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Analysis.Integration.L2.Parametric.FiberInnerSmoothness
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothnessScalar
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

section

/-! # The record rescalings on a common backward interval

For a given window of length `A`, omit the finite prefix for which the original
Ricci flow need not extend that far back in the new units. The record bounds
scalar curvature on the whole preceding interval. Nonnegative Ricci curvature
in dimension three then bounds the full curvature, in exactly the norm used
by pointed compactness.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Bundle Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)
  (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)

include hD hN in
omit [SigmaCompactSpace M] in
private theorem recordWindowSubset (i : ℕ) :
    let j := N + i
    let D := parabolicInterval P.D (Q.time j) (hamiltonBlowupScale P Q j) (hsel.2.2.1 j)
    Icc (-A) 0 ⊆ D.carrier ∧ Ioo (-A) 0 ⊆ D.regular := by
  let j := N + i
  have hwindow := hN j (Nat.le_add_right N i)
  have hscale := hsel.1 j
  have ht := hsel.2.2.1 j
  rw [hD] at ht
  have htT : Q.time j < T := ht.2
  constructor
  · intro s hs
    rw [parabolicInterval_carrier, hD]
    change 0 ≤ Q.time j + s / hamiltonBlowupScale P Q j ∧
      Q.time j + s / hamiltonBlowupScale P Q j < T
    have hlo : -(Q.time j) ≤ s / hamiltonBlowupScale P Q j :=
      (le_div_iff₀ hscale).mpr (by linarith [hs.1])
    have hhi := div_nonpos_of_nonpos_of_nonneg hs.2 hscale.le
    constructor <;> linarith
  · intro s hs
    rw [parabolicInterval_regular, hD]
    change 0 < Q.time j + s / hamiltonBlowupScale P Q j ∧
      Q.time j + s / hamiltonBlowupScale P Q j < T
    have hlo : -(Q.time j) < s / hamiltonBlowupScale P Q j :=
      (lt_div_iff₀ hscale).mpr (by linarith [hs.1])
    have hhi := div_neg_of_neg_of_pos hs.2 hscale
    constructor <;> linarith

/-- The pointed sequence on the common interval `[-A,0]`. Its `i`-th member is
the actual parabolic rescaling at record `N + i`, marked at that record point. -/
def recordFlowSeq : PointedFlowSeq.{u, v, w} I where
  D := RealTimeInterval.closed (-A) 0 (neg_nonpos.mpr hA.le)
  term i := {
    M := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := Q.point (N + i)
    S := (hamiltonRescaledSolution P Q hsel (N + i)).timeRestrict _
    isSolution := isSolutionOn_timeRestrict
      (parabolicSolution_isSolutionOn P.S P.isSmooth.isSolution _ _ (hsel.1 _) (hsel.2.2.1 _))
      (recordWindowSubset hT P hD Q hsel A N hN i).1
      (recordWindowSubset hT P hD Q hsel A N hN i).2 }

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact

/-- The scalar curvature at the marked point is exactly one in the new units. -/
theorem recordFlowSeq_marked_scalar_one (i : ℕ) :
    let F := (recordFlowSeq hT P hD Q hsel A hA N hN).term i
    F.S.scalar 0 F.basepoint = 1 := by
  change (hamiltonRescaledSolution P Q hsel (N + i)).scalar 0 (Q.point (N + i)) = 1
  rw [hamiltonRescaledSolution, parabolicSolution_scalar]
  exact hsel.2.2.2.2.1 (N + i)

/-- The squared norm of the full curvature of every rescaled flow is at most
`100²` at every point of every slice in the common closed window. -/
theorem recordFlowSeq_curvature_bound
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀) :
    ∀ i s, s ∈ Icc (-A) 0 → ∀ x, ((recordFlowSeq hT P hD Q hsel A hA N hN).term i).rmNormSq s x
      ≤ (100 : ℝ) ^ 2 := by
  have hric := hamilton_rescaled_ricci_nonnegative hT hM g₀ hpos P hD Q hsel
  have hrm := hamilton_rescaled_curvature_bound hM g₀ P Q hsel hric
  intro i s hs x
  change M at x
  let j := N + i
  let scale := hamiltonBlowupScale P Q j
  have hscale : 0 < scale := hsel.1 j
  have htime : -(scale * Q.time j) ≤ s := (neg_le_neg (hN j (Nat.le_add_right N i))).trans hs.1
  have hold := hrm j s x htime hs.2
  change Tensor0SBundle.normSq0S (I := I) ((hamiltonRescaledSolution P Q hsel j).base.metric s)
    x 4 ((hamiltonRescaledSolution P Q hsel j).base.rm04 s x) ≤ (100 : ℝ) ^ 2
  refine (parabolicRmNormSq (I := I) P.S (Q.time j) scale hscale (hsel.2.2.1 j) s x).le.trans ?_
  change scale⁻¹ ^ 2 * hamiltonRiemannNormSq P (hamiltonRescaledTime P Q j s) x ≤ (100 : ℝ) ^ 2
  calc
    _ ≤ scale⁻¹ ^ 2 * (100 ^ 2 * scale ^ 2) :=
      mul_le_mul_of_nonneg_left hold (sq_nonneg _)
    _ = _ := by field_simp [ne_of_gt hscale]

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # The marked injectivity bound for Hamilton’s record rescalings

A common lower volume bound for balls in the rescaled terminal metrics follows from
Perelman’s noncollapsing theorem. Cheeger–Gromov–Taylor then supplies one injectivity
radius at the marked points along a tail of the original sequence of records.
-/

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential
open scoped _root_.Manifold ContDiff ENNReal

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
/-- Below the intrinsic injectivity radius the exponential map is injective on the
open ball measured with the metric on the tangent space. -/
theorem HasInjRadiusAt.injOn_tangentBall
    {P : PointedRiemannianManifold.{u, v, w} I} {p : P.M} {ρ r : ℝ}
    (h : HasInjRadiusAt P p ρ) (hc : MetricComplete P) (hr : r < ρ) :
    Set.InjOn (expMap (I := I) P.metric p) {v | Real.sqrt (P.metric.inner p v v) < r} := by
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) := P.riemBundle
  let _ : (x : P.M) → InnerProductSpace ℝ (TangentSpace I x) := P.riemInner
  let _ : IsContinuousRiemannianBundle E (fun x : P.M => TangentSpace I x) := P.riemBundle_cont
  let _ : EMetricSpace P.M := P.emetricSpace
  let _ : CompleteSpace P.M := MetricComplete.complete P hc
  let hEnorm (x : P.M) (v : TangentSpace I x) :
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (P.metric.inner x v v)) := by
    with_unfolding_all
      exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm P.metric x v
  let F := normalFrame (I := I) P.metric p
  intro v hv w hw hEq
  obtain ⟨z, rfl⟩ := F.surjective v
  obtain ⟨q, rfl⟩ := F.surjective w
  apply congrArg F
  apply h.injOn_ball hc hr
  · simpa only [F, Set.mem_ofPred_eq, normalFrame_sqrt, Metric.mem_ball, dist_zero_right] using hv
  · simpa only [F, Set.mem_ofPred_eq, normalFrame_sqrt, Metric.mem_ball, dist_zero_right] using hw
  · change intrinsicFramedExp P.metric hEnorm p z = intrinsicFramedExp P.metric hEnorm p q
    rw [intrinsicFrame_apply, intrinsicFrame_apply,
      ← expMap_eq_expMapIntrinsic (I := I) P.metric hEnorm p]
    exact hEq

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open CheegerGromovCompactness Geometry.Curvature Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- One positive radius works for the marked exponential maps of every sufficiently
late record. The radius comes from volume noncollapsing and the injectivity estimate. -/
theorem eventually_record_exp_injective
    {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
    {g₀ : SmoothRiemannianMetric I M} (hg₀ : positiveRicciMetric (I := I) g₀)
    (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection (I := I) P Q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ j ≥ N,
      let g := (hamiltonRescaledSolution (I := I) P Q hsel j).base.metric 0
      Set.InjOn (Geometry.Riemannian.Exponential.expMap (I := I) g (Q.point j))
        {v | Real.sqrt (g.inner (Q.point j) v v) < ρ} := by
  classical
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  have hRic := hamilton_rescaled_ricci_nonnegative hT hM g₀ hg₀ P hD Q hsel
  have hRm := hamilton_rescaled_curvature_bound hM g₀ P Q hsel hRic
  have hW := hamilton_reference_radius_window P Q hsel
  let X := hamiltonSourceSequence hT P hD Q hsel hW
  obtain ⟨V, hV⟩ := exists_hamilton_vol hT hM P hD Q hsel hRm hW
  have hc : SeqMetricComplete (X.atZero (I := I)) := by
    refine ⟨fun i => ?_⟩
    change MetricComplete ((X.term i).atTime (I := I) 0)
    dsimp only [MetricComplete, PointedFlowData.atTime]
    refine @complete_of_compact (X.term i).M ?_ ?_
    with_unfolding_all exact hM.1
  have hconn (i : ℕ) :
      letI : TopologicalSpace ((X.atZero (I := I)).obj i).M := ((X.atZero (I := I)).obj i).topology
      ConnectedSpace ((X.atZero (I := I)).obj i).M := hM.2.1
  let bounds := hamiltonSourceCompactnessBounds hT hM.1 P hD Q hsel hRm hW
  let inj := flowInjOfVol X hc hconn bounds.atZeroGeom V hV
  let N := (hamiltonSourceLink hT P hD Q hsel hW).origIndex 0
  refine ⟨inj.ρ / 2, half_pos inj.pos, N, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (inj.bound i).injOn_tangentBall (hc.complete i) (half_lt_self inj.pos)

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Curvature derivative estimates through the last slice

On a sequence of closed manifolds a global curvature bound on a closed time
interval bounds every spatial curvature derivative after any positive waiting
time. A backward interval ending at the observation time has a fixed length, so
the same Shi constants work at the last time and everywhere on the shorter slab.
-/

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

/-- A positive waiting time gives bounds uniform in the point, time and sequence
index, including the right endpoint. The order of the derivative is arbitrary. -/
theorem exists_curvDerivBounds_on_terminalInterval
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    {t₀ a b K : ℝ} (hwait : t₀ < a) (hK : 0 < K)
    (hcarrier : Icc t₀ b ⊆ X.D.carrier) (hregular : Ioo t₀ b ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M)
    (hcurv : ∀ i t, t ∈ Icc t₀ b → ∀ x, (X.term i).rmNormSq t x ≤ K ^ 2) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ i m t, t ∈ Icc a b →
      ∀ x : (X.term i).M, curvDerivNorm m ((X.term i).S.base.metric t) x ≤ C m := by
  let δ := a - t₀
  have hδ : 0 < δ := sub_pos.mpr hwait
  let C : ℕ → ℝ := fun m =>
    shiLocalUniformBound (Module.finrank ℝ E) m (K * (δ / 4))
      ((1 / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * δ))) *
          Real.sqrt K / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (δ / 4)))) *
        K / Real.sqrt (δ / 4) ^ m
  refine ⟨C, fun m => div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le)
    (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
  intro i m t ht x
  let : CompactSpace (X.term i).M := hcompact i
  have hstart : t₀ ≤ t - δ := by dsimp [δ]; linarith [ht.1]
  have hsub : Icc (t - δ) t ⊆ Icc t₀ b := Icc_subset_Icc hstart ht.2
  have hreg : Ioo (t - δ) t ⊆ Ioo t₀ b := Ioo_subset_Ioo hstart ht.2
  have hball := (Geometry.Metric.isClosed_riemannianClosedBallOf
    ((X.term i).S.base.metric t) x 1).isCompact
  have hshi := shi_curvDerivNorm_on_terminal_ball (X.term i).S (X.term i).isSolution
    (a := t - δ) (b := t) (by linarith) hK zero_lt_one (hsub.trans hcarrier)
    (hreg.trans hregular) x hball
    (fun s hs y _ => hcurv i s (hsub hs) y) m t
    ⟨by linarith, le_rfl⟩ x (by
      rw [riemannianClosedBallOf, mem_ofPred_eq, riemannianEDistOf_self]
      exact bot_le)
  simpa only [show t - (t - δ) = δ by ring] using hshi

/-- The metrics at the terminal time have bounded geometry in the sense of the
pointed metric compactness theorem. The derivative bounds use only earlier times. -/
noncomputable def boundedGeometry_at_terminalTime
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    {t₀ b K : ℝ} (ht : t₀ < b) (hK : 0 < K)
    (hcarrier : Icc t₀ b ⊆ X.D.carrier) (hregular : Ioo t₀ b ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M)
    (hcurv : ∀ i t, t ∈ Icc t₀ b → ∀ x, (X.term i).rmNormSq t x ≤ K ^ 2) :
    SeqBoundedGeometry (I := I) (X.atTime b) :=
  let bounds := exists_curvDerivBounds_on_terminalInterval X ht hK hcarrier hregular
    hcompact hcurv
  { C := Classical.choose bounds
    nonneg := (Classical.choose_spec bounds).1
    bound := fun i m => (Classical.choose_spec bounds).2 i m b (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) }

end DifferentialGeometry.CheegerGromovCompactness

end

end

section

/-!
# Pointed comparison domains for the terminal slice

Curvature derivatives and a marked injectivity bound give a connected complete
limit. The canonical comparison domains have compact closures nested inside the
next domain. This retains both the reference metric used to estimate the flow
and the topology of the exhaustion.
-/

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped _root_.Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Pointed smooth compactness with a connected complete limit and precompact
nested comparison domains, using the terminal slice's bounded geometry. -/
theorem exists_connected_canonical_metric_compactness_of_bounded_geometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete X)
    (hconnected : ∀ i : ℕ,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hgeom : SeqBoundedGeometry X) (hinj : BaseInjBound X) :
    Nonempty (ConnectedCanonicalMetricCompactness X) := by
  let seed := metricCompactSeedOfBoundedGeometry X hcomplete hgeom hinj hconnected
  obtain ⟨charts⟩ :=
    nonempty_bounded_geometry_normal_chart_data X hcomplete hconnected hgeom
      seed.decay seed.realizes
  apply exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
    X hcomplete hconnected
  exact seed.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry
    charts hcomplete hconnected

end DifferentialGeometry.CheegerGromovCompactness

end

section

/-! # Pullback convergence through the terminal time

The metric at time zero supplies the comparison maps. On each ball of the limit, discard a
finite prefix so that these maps are defined throughout the ball. The local Ricci flows
below are their actual pullbacks. A single subsequence works on all balls.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter _root_.Manifold TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Pointed convergence measured with the fixed terminal metric on the balls of the limit.
The index shift on each ball only omits maps whose domains need not yet contain it. -/
structure TerminalPullbackConvergence (X : PointedFlowSeq.{u, v, w} I)
    (P : PointedRiemannianManifold.{u, v, w} I) (f : ℕ → ℕ)
    (F : PointedRiemannianConvergenceMaps (X.atZero (I := I)) P f)
    (G : ℝ → SmoothRiemannianMetric I P.M) (b : ℝ) where
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  patch : ℕ → Opens P.M
  ball : ∀ k, (patch k : Set P.M) =
    riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)
  cover : ∀ x : P.M, ∃ k, x ∈ patch k
  offset : ℕ → ℕ
  domain : ∀ k i, (patch k : Set P.M) ⊆ F.source (subseq (i + offset k))
  pullback : ∀ k, ℕ → SolutionOn (I := I) (M := patch k) X.D
  solution : ∀ k i, IsSolutionOn (pullback k i)
  inner_eq : ∀ k i t (x : patch k) (v w : TangentSpace I x),
    ((pullback k i).base.metric t).inner x v w =
      ((X.term (f (subseq (i + offset k)))).S.base.metric t).inner
        (F.map (subseq (i + offset k)) x)
        (mfderiv I I (fun z : patch k => F.map (subseq (i + offset k)) z) x v)
        (mfderiv I I (fun z : patch k => F.map (subseq (i + offset k)) z) x w)
  convergence : ∀ k (K : Set (patch k)), IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-b) 0,
      metricDerivNormSupOn K p ((pullback k i).base.metric t)
        ((G t).restrictOpen (patch k)) (P.metric.restrictOpen (patch k)) < ε

private theorem restrictOpen_pullback_pairing {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N]
    (m : SmoothRiemannianMetric I N) (W : Opens N) (φ : M → W)
    (e : M → N) (he : Subtype.val ∘ φ = e) (x : M) (v w : TangentSpace I x) :
    (m.restrictOpen W).inner (φ x) (mfderiv I I φ x v) (mfderiv I I φ x w) =
      m.inner (e x) (mfderiv I I e x v) (mfderiv I I e x w) := by
  subst e
  rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := I) (J := I) W φ x]
  rfl

set_option maxHeartbeats 1000000 in
-- Identifying the restricted tangent bundles in the glued pullback takes extra elaboration steps.
/-- Extend a canonical terminal metric limit across a backward window, using a common
subsequence and a single Ricci flow obtained by gluing the compatible limits on balls. -/
theorem exists_terminal_pullback_limit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    (X : PointedFlowSeq.{u, v, w} I) {P : PointedRiemannianManifold.{u, v, w} I}
    {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps (X.atZero (I := I)) P f) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (hconn : ConnectedSpace P.M)
    {A b : ℝ} (hb : 0 < b) (hbA : b < A)
    (hcar : Icc (-A) 0 ⊆ X.D.carrier) (hreg : Ioo (-A) 0 ⊆ X.D.regular)
    (hjets : ∀ q : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n t, t ∈ Icc (-b) 0 →
      ∀ x, curvDerivNorm q ((X.term n).S.base.metric t) x ≤ B) :
    ∃ G : ℝ → SmoothRiemannianMetric I P.M, G 0 = P.metric ∧
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
        (RealTimeInterval.closed (-b) 0 (neg_nonpos.mpr hb.le))) ∧
      Nonempty (TerminalPullbackConvergence X P f F G b) := by
  classical
  let W : ∀ (_ : ℕ) (n : ℕ), Opens (X.term n).M := fun _ _ => ⊤
  let h : ∀ k n, ℝ → SmoothRiemannianMetric I (W k n) :=
    fun k n t => ((X.term n).S.base.metric t).restrictOpen (W k n)
  let R (k n : ℕ) : SolutionOn (I := I) (M := W k n) X.D := {base.metric := h k n}
  have hR (k n : ℕ) : IsSolutionOn (R k n) := by
    let : SigmaCompactSpace (W k n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (W k n).isOpen)
    exact isSolutionOn_restrictOpen (X.term n).S (X.term n).isSolution (W k n)
  let long := RealTimeInterval.closed (-A) 0 (neg_nonpos.mpr (hb.trans hbA).le)
  have hRlong (k n : ℕ) : IsSolutionOn ((R k n).timeRestrict long) :=
    isSolutionOn_timeRestrict (hR k n) hcar hreg
  obtain ⟨V, N, hV, hsrc, φ, hφ, hφeq, g, hg0, hgsol, hcompat, ψ, hψ, hconv⟩ :=
    exists_local_flow_limits_of_pointed_convergence_of_local_solutions hf F C hcanonical
      hcomplete hconn (fun _ => A) (fun _ => b) (fun _ => hb) (fun _ => hbA) W h
      (fun _ => .of_forall fun _ => subset_univ _)
      (fun k => .of_forall fun n => hRlong k n)
      (fun _ => .of_forall fun _ => rfl)
      (fun k m => by
        obtain ⟨B, hB, hbn⟩ := hjets m
        refine ⟨B, hB, .of_forall fun n t ht x _ => ?_⟩
        exact (curvDerivNorm_restrictOpen ((X.term n).S.base.metric t) (W k n) m x).trans_le
          (hbn n t ht x.val))
      (fun _ _ => .of_forall fun _ _ _ _ => rfl)
  have hcover (y : P.M) : ∃ k, y ∈ V k := by
    let := hconn
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint y
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint y).toReal)
    refine ⟨k, ?_⟩
    change y ∈ (V k : Set P.M)
    rw [hV]
    apply (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr
    push_cast
    linarith
  obtain ⟨G, hGsol, hG⟩ := exists_solution_of_compatible_open_cover V hcover g hgsol
    (fun k l t ht => hcompat k l t ht ht)
  have hG0 : G 0 = P.metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    obtain ⟨k, hy⟩ := hcover y
    exact congrArg (fun m : SmoothRiemannianMetric I (V k) => m.inner ⟨y, hy⟩ v w)
      ((hG k 0 ⟨by linarith, le_rfl⟩).trans (hg0 k))
  let j := fun k i => ψ (i + N k)
  have hj (k i) : N k ≤ j k i := (Nat.le_add_left _ _).trans (hψ.id_le _)
  let L := fun k i => (R k (f (j k i))).localPullback
    (φ k (j k i) (hj k i)) (hφ k (j k i) (hj k i))
  refine ⟨G, hG0, hGsol, ⟨{
    subseq := ψ, strictMono := hψ, patch := V, ball := hV, cover := hcover, offset := N,
    domain := fun k i => hsrc k _ (hj k i), pullback := L,
    solution := fun k i => by
      let : SigmaCompactSpace (W k (f (j k i))) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (W k (f (j k i))).isOpen)
      exact (hR k (f (j k i))).localPullback _ _,
    inner_eq := ?_, convergence := ?_ }⟩⟩
  · intro k i t x v w
    let Φ := φ k (j k i) (hj k i)
    have heq : (Subtype.val ∘ Φ) = fun z : V k => F.map (j k i) z :=
      funext (hφeq k (j k i) (hj k i))
    refine (localPullMetric_inner (I := I) (J := I) (h k (f (j k i)) t)
      Φ (hφ k (j k i) (hj k i)) x v w).trans ?_
    exact restrictOpen_pullback_pairing ((X.term (f (j k i))).S.base.metric t)
      (W k (f (j k i))) Φ _ heq x v w
  · intro k K hK p ε hε
    obtain ⟨m, hm⟩ := hconv k K hK p ε hε
    refine ⟨m, fun i hi t ht => ?_⟩
    obtain ⟨_, hh⟩ := hm (i + N k) (hi.trans (Nat.le_add_right _ _))
    rw [hG k t ht]
    exact hh t ht

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Completeness at earlier times of a pointed flow limit

The same comparison map pulls back the metrics at time zero and at time `t`.
An inequality between their quadratic forms therefore holds on each comparison
domain and passes to the limit under convergence of order zero. A positive
global lower bound by the complete terminal metric implies completeness.
-/

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter _root_.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Transfer the uniform lower metric comparison on the approximating flows to
the actual limiting flow and deduce completeness of its slice at time `t`. -/
theorem TerminalPullbackConvergence.complete_at
    {X : PointedFlowSeq.{u, v, w} I} {P : PointedRiemannianManifold.{u, v, w} I} {f : ℕ → ℕ}
    {F : PointedRiemannianConvergenceMaps (X.atZero (I := I)) P f}
    {G : ℝ → SmoothRiemannianMetric I P.M} {b : ℝ} (Y : TerminalPullbackConvergence X P f F G b)
    (hcomplete : MetricComplete P) (hzero : G 0 = P.metric) {t : ℝ} (ht : t ∈ Icc (-b) 0)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ i x (v : TangentSpace I x),
      c * ((X.term i).S.base.metric 0).inner x v v ≤ ((X.term i).S.base.metric t).inner x v v) :
    MetricComplete ({P with metric := G t} : PointedRiemannianManifold I) := by
  apply MetricComplete.complete_of_lower P hcomplete (G t) c hc
  intro x v
  obtain ⟨k, hx⟩ := Y.cover x
  let z : Y.patch k := ⟨x, hx⟩
  have hcv (s : ℝ) (hs : s ∈ Icc (-b) 0) :
      MetricCPConvergenceOn ({z} : Set (Y.patch k)) 0
        (fun i => (Y.pullback k i).base.metric s) ((G s).restrictOpen (Y.patch k))
        (P.metric.restrictOpen (Y.patch k)) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Y.convergence k {z} isCompact_singleton 0 ε hε
    exact ⟨N, fun i hi => hN i hi s hs⟩
  have h0 := (hcv 0 ⟨ht.1.trans ht.2, le_rfl⟩).tendsto_inner
    isCompact_singleton (mem_singleton z) v v
  have h1 := (hcv t ht).tendsto_inner isCompact_singleton (mem_singleton z) v v
  have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul h0) h1 (fun i => by
    change c * ((Y.pullback k i).base.metric 0).inner z v v ≤
      ((Y.pullback k i).base.metric t).inner z v v
    rw [Y.inner_eq k i 0 z v v, Y.inner_eq k i t z v v]
    exact hlower _ _ _)
  rw [hzero] at h
  exact h

/-- Each comparison ball has compact closure contained in the next comparison ball.
The radius is measured in the complete terminal metric. -/
theorem TerminalPullbackConvergence.patch_precompact [I.Boundaryless]
    {X : PointedFlowSeq.{u, v, w} I} {P : PointedRiemannianManifold.{u, v, w} I} {f : ℕ → ℕ}
    {F : PointedRiemannianConvergenceMaps (X.atZero (I := I)) P f}
    {G : ℝ → SmoothRiemannianMetric I P.M} {b : ℝ} (Y : TerminalPullbackConvergence X P f F G b)
    (hcomplete : MetricComplete P) (hconn : ConnectedSpace P.M) (k : ℕ) :
    IsCompact (closure (Y.patch k : Set P.M)) ∧
      closure (Y.patch k : Set P.M) ⊆ Y.patch (k + 1) := by
  let r (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) / 2
  have hsub : closure (Y.patch k : Set P.M) ⊆
      riemannianClosedBallOf P.metric P.basepoint (r k) := by
    rw [Y.ball k]
    apply closure_minimal _ (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
    intro x hx
    exact (show riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal (r k) from hx).le
  constructor
  · by_cases hd : Module.finrank ℝ E = 0
    · let := hconn
      let : Subsingleton P.M := subsingleton_of_preconnected_of_finrank_eq_zero I hd
      exact (Set.toFinite _).isCompact
    · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
      obtain ⟨proper⟩ := exists_proper_metric_on P hcomplete hconn
      exact (proper.isCompact_riemannianClosedBallOf P _ _).of_isClosed_subset isClosed_closure hsub
  · intro x hx
    rw [Y.ball (k + 1)]
    change riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal (r (k + 1))
    apply (show riemannianEDistOf P.metric P.basepoint x ≤ ENNReal.ofReal (r k)
      from hsub hx).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp [r]; positivity)).mpr
    dsimp [r]
    push_cast
    linarith

end DifferentialGeometry.PDE.RicciFlow

end

section

/-!
# The terminal limit in dimension zero

Every connected pointed zero-dimensional manifold has exactly one point.
The maps onto the sequence members are global diffeomorphisms and every
pulled-back metric agrees with the limit metric at every time.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set _root_.Manifold TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff ENNReal

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- The unique map between two pointed singleton manifolds is a diffeomorphism. -/
private def pointDiffeomorph {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H N] [Subsingleton M] [Subsingleton N]
    (p : M) (q : N) : M ≃ₘ⟮I, I⟯ N where
  toFun _ := q
  invFun _ := p
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  contMDiff_toFun := contMDiff_const
  contMDiff_invFun := contMDiff_const

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem inner_eq_zero_of_zero_model {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [Subsingleton E] (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) : g.inner x v w = 0 := by
  let : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
  rw [show w = 0 from Subsingleton.elim _ _, map_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem metric_eq_of_zero_model {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [Subsingleton E] (g h : SmoothRiemannianMetric I M) : g = h := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact (inner_eq_zero_of_zero_model g x v w).trans (inner_eq_zero_of_zero_model h x v w).symm

/-- In dimension zero the entire sequence converges, with each comparison map
defined everywhere. -/
theorem terminalTimeCompactness_of_finrank_zero
    (X : PointedFlowSeq.{u, v, w} I) (hdim : Module.finrank ℝ E = 0)
    (hconnected : ∀ i, ConnectedSpace (X.term i).M) {a : ℝ} (ha : 0 < a)
    (hcarrier : Icc (-a) 0 ⊆ X.D.carrier) (hregular : Ioo (-a) 0 ⊆ X.D.regular) :
    ∃ (P : PointedRiemannianManifold.{u, v, w} I) (f : ℕ → ℕ)
      (F : PointedRiemannianConvergenceMaps (X.atZero (I := I)) P f)
      (G : ℝ → SmoothRiemannianMetric I P.M),
      StrictMono f ∧ ConnectedSpace P.M ∧ G 0 = P.metric ∧
      (∀ t ∈ Icc (-a) 0, MetricComplete {P with metric := G t}) ∧
      IsSolutionOn ({base.metric := G} : SolutionOn (I := I) (M := P.M)
        (RealTimeInterval.closed (-a) 0 (neg_nonpos.mpr ha.le))) ∧
      Nonempty (TerminalPullbackConvergence X P f F G a) := by
  classical
  let P := (X.term 0).atTime (I := I) 0
  let G : ℝ → SmoothRiemannianMetric I P.M := (X.term 0).S.base.metric
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : Subsingleton E := Module.finrank_zero_iff.mp hdim
  let uniqueTerm (i : ℕ) : Subsingleton (X.term i).M := by
    let := hconnected i
    exact DifferentialGeometry.subsingleton_of_preconnected_of_finrank_eq_zero I hdim
  let : Subsingleton P.M := uniqueTerm 0
  let d (i : ℕ) : P.M ≃ₘ⟮I, I⟯ (X.term i).M := by
    let := uniqueTerm i
    exact pointDiffeomorph P.basepoint (X.term i).basepoint
  let F : PointedRiemannianConvergenceMaps (X.atZero (I := I)) P id := {
    partialDiffeomorph := fun i => (d i).toPartialDiffeomorph
    source_exhausts := {
      isOpen := fun _ => isOpen_univ
      mono_step := fun _ => subset_rfl
      subset := fun K _ => ⟨0, fun _ _ => subset_univ K⟩ }
    base_mem := fun _ => mem_univ _
    basepoint_map := fun _ => rfl }
  refine ⟨P, id, F, G, strictMono_id, hconnected 0, rfl, ?_, ?_, ?_⟩
  · intro t _
    unfold MetricComplete
    infer_instance
  · exact isSolutionOn_timeRestrict (X.term 0).isSolution hcarrier hregular
  · let V : Opens P.M := ⊤
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let L (i : ℕ) : SolutionOn (I := I) (M := V) X.D :=
      {base.metric := fun t => ((((X.term i).S).pullback (d i)).base.metric t).restrictOpen V}
    refine ⟨{
      subseq := id, strictMono := strictMono_id, patch := fun _ => V, ball := ?_
      cover := fun _ => ⟨0, mem_univ _⟩, offset := fun _ => 0
      domain := fun _ _ => subset_univ _, pullback := fun _ => L, solution := ?_
      inner_eq := ?_, convergence := ?_ }⟩
    · intro k
      ext x
      rw [show x = P.basepoint from Subsingleton.elim _ _]
      change True ↔ riemannianEDistOf P.metric P.basepoint P.basepoint <
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / 2)
      rw [riemannianEDistOf_self, true_iff]
      positivity
    · exact fun _ i => isSolutionOn_restrictOpen _
        ((X.term i).isSolution.pullback (X.term i).S (d i)) V
    · intro k i t x v w
      exact (inner_eq_zero_of_zero_model _ _ _ _).trans (inner_eq_zero_of_zero_model _ _ _ _).symm
    · intro k K _ p ε hε
      refine ⟨0, fun i _ t _ => ?_⟩
      rw [metric_eq_of_zero_model ((L i).base.metric t) ((G t).restrictOpen V),
        metricDerivNormSupOn_self]
      exact hε

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Smooth pointed Ricci-flow compactness through the terminal time

The comparison maps are chosen with the metrics at time zero. Spatial and time derivatives
of their pullbacks converge on every compact chart set of the complete limit. Derivatives
at the right endpoint are taken from within the closed interval.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set Bundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Perelman.KappaSolutions DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- All mixed metric derivatives converge uniformly on compact chart sets times the
whole interval. The derivative of order `q` is taken within the time interval, before the
spatial derivative of order `r` in the fixed comparison chart. -/
def UniformMixedMetricConvergenceOn
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) : Prop :=
  ∀ (p : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I p).target →
    ∀ (r q : ℕ) (slots : Fin 2 → Fin (Module.finrank ℝ E)) (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField (g n s) ((extChartAt I p).symm z)) J t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField (G s) ((extChartAt I p).symm z)) J t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε

/-- The Ricci equation upgrades uniform spatial convergence to all mixed derivatives,
including one-sided time derivatives at zero. The earlier time `-b` supplies room at
the left endpoint of the desired window. -/
theorem uniformMixedMetricConvergenceOn_of_spatial [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {D : RealTimeInterval}
    (S : ℕ → SolutionOn (I := I) (M := M) D) (hS : ∀ i, IsSolutionOn (S i))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcar : Icc (-b) 0 ⊆ D.carrier) (hreg : Ioo (-b) 0 ⊆ D.regular)
    (L : SolutionOn (I := I) (M := M) (RealTimeInterval.closed (-b) 0 (by linarith)))
    (hL : IsSolutionOn L) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ (K : Set M), IsCompact K → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (-a) 0,
        metricDerivNormSupOn K r ((S i).base.metric t) (L.base.metric t) R < ε) :
    UniformMixedMetricConvergenceOn (fun i => (S i).base.metric) L.base.metric (Icc (-a) 0) := by
  let D' := RealTimeInterval.closed (-b) 0 (by linarith)
  intro p K hK hKt r q slots ε hε
  exact uniform_ordinary_metric_jets_of_metric_convergence_on_closed_interval
    (fun i => (S i).timeRestrict D') (fun i => isSolutionOn_timeRestrict (hS i) hcar hreg)
    L hL (neg_lt_neg hab) (neg_neg_of_pos ha) rfl Subset.rfl isCompact_Icc Subset.rfl p
    (isOpen_extChartAt_target (I := I) p) Subset.rfl R hconv hK hKt r q slots ε hε

variable [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Apply Shi's estimates at zero and extract one connected complete pointed metric limit. -/
theorem exists_connected_terminal_metric_limit [NeZero (Module.finrank ℝ E)]
    (X : PointedFlowSeq.{u, v, w} I) {A K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hcar : Icc (-A) 0 ⊆ X.D.carrier) (hreg : Ioo (-A) 0 ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M) (hconn : ∀ i, ConnectedSpace (X.term i).M)
    (hcurv : ∀ i t, t ∈ Icc (-A) 0 → ∀ x, (X.term i).rmNormSq t x ≤ K ^ 2)
    (hinj : BaseInjBound (X.atZero (I := I))) :
    Nonempty (ConnectedCanonicalMetricCompactness (X.atZero (I := I))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hcomplete : SeqMetricComplete (X.atZero (I := I)) := by
    refine ⟨fun i => ?_⟩
    let : CompactSpace ((X.atZero (I := I)).obj i).M := hcompact i
    unfold MetricComplete
    infer_instance
  exact exists_connected_canonical_metric_compactness_of_bounded_geometry _ hcomplete hconn
    (boundedGeometry_at_terminalTime X (neg_neg_of_pos hA) hK hcar hreg hcompact hcurv) hinj

omit [I.Boundaryless] in
/-- A global curvature bound gives a lower metric comparison with the terminal slice
whose constant at a given time works on every manifold in the sequence. -/
theorem exists_lower_metric_bound_against_terminal_slice (X : PointedFlowSeq.{u, v, w} I)
    {A R t : ℝ} (hA : 0 < A) (ht : t ∈ Icc (-A) 0)
    (hcar : Icc (-A) 0 ⊆ X.D.carrier) (hreg : Ioo (-A) 0 ⊆ X.D.regular)
    (hcurv : ∀ i s, s ∈ Icc (-A) 0 → ∀ x, (X.term i).rmNormSq s x ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ i (x : (X.term i).M) (v : TangentSpace I x),
      c * ((X.term i).S.base.metric 0).inner x v v ≤ ((X.term i).S.base.metric t).inner x v v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨(metricEquivalenceFactor 1 B t 0)⁻¹, inv_pos.mpr ?_, ?_⟩
  · simp only [metricEquivalenceFactor, one_mul, Real.exp_pos]
  · intro i x v
    have hquad := twoTensorQuadBound_of_solutions (fun _ => (X.term i).S)
      univ (-A) 0 R (fun _ s hs y _ => hcurv i s hs y)
    have heq := metric_uniform_equivalent_on_closed_interval_of_solution
      (X.term i).S (X.term i).isSolution (neg_neg_of_pos hA) hcar hreg
      (right_mem_Icc.mpr (neg_nonpos.mpr hA.le)) hB
      (fun s hs y hy w => hquad.2 0 s hs y hy w)
    exact ((heq 0 t ht).2 x (mem_univ _) v).1

/-- Restrict the convergence interval using the same sequence, patches and comparison maps. -/
def TerminalPullbackConvergence.shorten
    {X : PointedFlowSeq.{u, v, w} I} {P : PointedRiemannianManifold.{u, v, w} I} {f : ℕ → ℕ}
    {F : PointedRiemannianConvergenceMaps (X.atZero (I := I)) P f}
    {G : ℝ → SmoothRiemannianMetric I P.M} {a b : ℝ}
    (Y : TerminalPullbackConvergence X P f F G b) (hab : a ≤ b) :
    TerminalPullbackConvergence X P f F G a where
  subseq := Y.subseq
  strictMono := Y.strictMono
  patch := Y.patch
  ball := Y.ball
  cover := Y.cover
  offset := Y.offset
  domain := Y.domain
  pullback := Y.pullback
  solution := Y.solution
  inner_eq := Y.inner_eq
  convergence k K hK p ε hε := by
    obtain ⟨j, hj⟩ := Y.convergence k K hK p ε hε
    exact ⟨j, fun i hi t ht => hj i hi t (Icc_subset_Icc_left (neg_le_neg hab) ht)⟩

/-- A pointed smooth flow limit, complete at every time of the closed interval.
The actual subsequence in the original sequence is `subseq ∘ pullbacks.subseq`.
The comparison embeddings come from `maps` along this subsequence. Their restrictions
to the expanding balls are independent of time. -/
structure TerminalTimeLimit (X : PointedFlowSeq.{u, v, w} I) (a : ℝ) (ha : 0 < a) where
  limit : PointedRiemannianManifold.{u, v, w} I
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  maps : PointedRiemannianConvergenceMaps (X.atZero (I := I)) limit subseq
  metric : ℝ → SmoothRiemannianMetric I limit.M
  connected : ConnectedSpace limit.M
  terminal : metric 0 = limit.metric
  complete : ∀ t ∈ Icc (-a) 0, MetricComplete ({ limit with metric := metric t } :
    PointedRiemannianManifold I)
  solution : IsSolutionOn ({ base.metric := metric } : SolutionOn (I := I) (M := limit.M)
    (RealTimeInterval.closed (-a) 0 (neg_nonpos.mpr ha.le)))
  smoothThroughEndpoints : ∀ p : limit.M, ∃ V : Set E,
    IsOpen V ∧ extChartAt I p p ∈ V ∧ V ⊆ (extChartAt I p).target ∧
    ∀ (q : ℕ) (i j : Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞ (fun z : ℝ × E => iteratedDerivWithin q
        (fun s => chartGramOnE (I := I) (metric s) p i j z.2) (Icc (-a) 0) z.1)
        (Icc (-a) 0 ×ˢ V)
  pullbacks : TerminalPullbackConvergence X limit subseq maps metric a
  mixed : ∀ k, UniformMixedMetricConvergenceOn (fun i => (pullbacks.pullback k i).base.metric)
    (fun t => (metric t).restrictOpen (pullbacks.patch k)) (Icc (-a) 0)

/-- The single sequence of basepoint-preserving comparison embeddings used for the
space-time limit. On each fixed ball, only a finite prefix is omitted. -/
def TerminalTimeLimit.comparisonMaps
    {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit X a ha) :
    PointedRiemannianConvergenceMaps (X.atZero (I := I)) L.limit (L.subseq ∘ L.pullbacks.subseq) :=
  L.maps.compSubseq L.pullbacks.subseq L.pullbacks.strictMono

omit [I.Boundaryless] in
/-- The domains of the actual comparison embeddings eventually contain every compact
subset of the pointed limit. -/
theorem TerminalTimeLimit.comparison_domains_exhaust
    {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit X a ha) :
    ExhaustsByOpen (fun i => L.maps.source (L.pullbacks.subseq i)) :=
  L.maps.source_exhausts.comp_subseq L.pullbacks.strictMono

omit [I.Boundaryless] in
/-- Every compact set lies in one of the same open balls on which the pullback flows
and all their mixed derivatives converge. -/
theorem TerminalTimeLimit.compact_subset_patch
    {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit X a ha)
    (K : Set L.limit.M) (hK : IsCompact K) : ∃ k, K ⊆ L.pullbacks.patch k := by
  let V := fun k => (L.pullbacks.patch k : Set L.limit.M)
  have hm : Monotone V := by
    intro i j hij
    simp only [V, L.pullbacks.ball]
    apply riemannianBallOf_mono
    gcongr
  exact hK.elim_directed_cover V (fun k => (L.pullbacks.patch k).isOpen)
    (fun x _ => mem_iUnion.mpr (L.pullbacks.cover x)) hm.directed_le

private theorem terminal_time_compactness_positive [NeZero (Module.finrank ℝ E)]
    (X : PointedFlowSeq.{u, v, w} I) {A a K : ℝ} (ha : 0 < a) (haA : a < A) (hK : 0 < K)
    (hcar : Icc (-A) 0 ⊆ X.D.carrier) (hreg : Ioo (-A) 0 ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M) (hconn : ∀ i, ConnectedSpace (X.term i).M)
    (hcurv : ∀ i t, t ∈ Icc (-A) 0 → ∀ x, (X.term i).rmNormSq t x ≤ K ^ 2)
    (hinj : BaseInjBound (X.atZero (I := I))) : Nonempty (TerminalTimeLimit X a ha) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let b := (A + a) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hbA : b < A := by dsimp [b]; linarith
  have hb : 0 < b := ha.trans hab
  have hsub : Icc (-a) (0 : ℝ) ⊆ Icc (-b) 0 := Icc_subset_Icc_left (neg_le_neg hab.le)
  have hcarb : Icc (-b) (0 : ℝ) ⊆ X.D.carrier :=
    (Icc_subset_Icc_left (neg_le_neg hbA.le)).trans hcar
  have hregb : Ioo (-b) (0 : ℝ) ⊆ X.D.regular :=
    (Ioo_subset_Ioo_left (neg_le_neg hbA.le)).trans hreg
  obtain ⟨seed⟩ := exists_connected_terminal_metric_limit X (ha.trans haA) hK
    hcar hreg hcompact hconn hcurv hinj
  let mc := seed.canonical.compactness
  obtain ⟨C, hC, hbounds⟩ := exists_curvDerivBounds_on_terminalInterval X (neg_lt_neg hbA)
    hK hcar hreg hcompact hcurv
  obtain ⟨G, hzero, hsol, ⟨Y⟩⟩ := exists_terminal_pullback_limit X mc.strictMono mc.maps
    mc.convergence.metrics seed.canonical.domain_eq_canonical mc.limit_complete seed.connected
    hb hbA hcar hreg (fun q => ⟨C q, hC q, fun i => hbounds i q⟩)
  refine ⟨{
    limit := mc.limit
    subseq := mc.subseq
    strictMono := mc.strictMono
    maps := mc.maps
    metric := G
    connected := seed.connected
    terminal := hzero
    complete := ?_
    solution := ?_
    smoothThroughEndpoints := ?_
    pullbacks := Y.shorten hab.le
    mixed := ?_ }⟩
  · intro t ht
    obtain ⟨c, hc, hlower⟩ := exists_lower_metric_bound_against_terminal_slice X (ha.trans haA)
      (Icc_subset_Icc_left (neg_le_neg haA.le) ht) hcar hreg hcurv
    exact Y.complete_at mc.limit_complete hzero (hsub ht) hc hlower
  · exact isSolutionOn_timeRestrict hsol hsub (Ioo_subset_Ioo_left (neg_le_neg hab.le))
  · exact Perelman.CanonicalNeighborhood.FiniteHorn.solution_chartGram_timeJets_contDiffOn_closed
      _ hsol (neg_lt_neg hab) (neg_neg_of_pos ha) Subset.rfl Subset.rfl
  · intro k
    let : SigmaCompactSpace (Y.patch k) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (Y.patch k).isOpen)
    apply uniformMixedMetricConvergenceOn_of_spatial (Y.pullback k) (Y.solution k) ha hab
      hcarb hregb _ (isSolutionOn_restrictOpen _ hsol (Y.patch k))
      (mc.limit.metric.restrictOpen (Y.patch k))
    intro K hK r ε hε
    exact (Y.shorten hab.le).convergence k K hK r ε hε

/-- Positive-dimensional form using the foundation's intrinsic injectivity radius directly. -/
theorem terminal_time_compactness_of_intrinsic_injRadius [NeZero (Module.finrank ℝ E)]
    (X : PointedFlowSeq.{u, v, w} I) {A a : ℝ} (ha : 0 < a) (haA : a < A)
    (hcar : Icc (-A) 0 ⊆ X.D.carrier) (hreg : Ioo (-A) 0 ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M) (hconn : ∀ i, ConnectedSpace (X.term i).M)
    (hcurv : ∃ R : ℝ, ∀ i t, t ∈ Icc (-A) 0 → ∀ x, (X.term i).rmNormSq t x ≤ R)
    (hinj : BaseInjBound (X.atZero (I := I))) : Nonempty (TerminalTimeLimit X a ha) := by
  obtain ⟨R, hR⟩ := hcurv
  let K := max R 1
  have hK₁ : 1 ≤ K := le_max_right _ _
  have hRK : R ≤ K ^ 2 := (le_max_left R 1).trans (by nlinarith)
  exact terminal_time_compactness_positive X ha haA (zero_lt_one.trans_le hK₁)
    hcar hreg hcompact hconn (fun i t ht x => (hR i t ht x).trans hRK) hinj

/-- One radius on which every marked exponential map at time zero is injective.
The tangent-ball formulation applies directly in dimension zero as well. -/
def TerminalBasepointInjectivity (X : PointedFlowSeq.{u, v, w} I) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, let p := (X.term i).basepoint
    let g := (X.term i).S.base.metric 0
    Set.InjOn (Geometry.Riemannian.Exponential.expMap (I := I) g p)
      {v | Real.sqrt (g.inner p v v) < ρ}

/-- **Terminal-time smooth pointed compactness for closed manifolds of arbitrary fixed
dimension.** A common upper curvature bound on `[-A,0]` and a common positive
injectivity-radius bound at time zero give a complete pointed smooth flow limit
on each shorter closed interval `[-a,0]`. -/
theorem terminal_time_compactness (X : PointedFlowSeq.{u, v, w} I)
    {A a : ℝ} (ha : 0 < a) (haA : a < A)
    (hcar : Icc (-A) 0 ⊆ X.D.carrier) (hreg : Ioo (-A) 0 ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M) (hconn : ∀ i, ConnectedSpace (X.term i).M)
    (hcurv : ∃ R : ℝ, ∀ i t, t ∈ Icc (-A) 0 → ∀ x, (X.term i).rmNormSq t x ≤ R)
    (hinj : TerminalBasepointInjectivity X) : Nonempty (TerminalTimeLimit X a ha) := by
  classical
  by_cases hd : Module.finrank ℝ E = 0
  · obtain ⟨P, f, F, G, hf, hconnP, hzero, hcomplete, hsol, ⟨Y⟩⟩ :=
      terminalTimeCompactness_of_finrank_zero X hd hconn ha
        ((Icc_subset_Icc_left (neg_le_neg haA.le)).trans hcar)
        ((Ioo_subset_Ioo_left (neg_le_neg haA.le)).trans hreg)
    refine ⟨{
      limit := P
      subseq := f
      strictMono := hf
      maps := F
      metric := G
      connected := hconnP
      terminal := hzero
      complete := hcomplete
      solution := hsol
      smoothThroughEndpoints := ?_
      pullbacks := Y
      mixed := ?_ }⟩
    · intro p
      refine ⟨(extChartAt I p).target, isOpen_extChartAt_target p,
        (extChartAt I p).map_source (mem_extChartAt_source p), Subset.rfl, fun _ i => ?_⟩
      exact False.elim (by have h := i.isLt; omega)
    · intro k p Q _ _ r q slots
      exact False.elim (by have h := (slots 0).isLt; omega)
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    obtain ⟨ρ, hρ, hInj⟩ := hinj
    exact terminal_time_compactness_of_intrinsic_injRadius X ha haA
      hcar hreg hcompact hconn hcurv
      ⟨ρ, hρ, fun i => hasInjRadiusAt_of_expMap_injOn _ _ hρ (hInj i)⟩

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Terminal-time compactness for Hamilton's curvature records

The curvature estimate applies throughout the common backward interval. The
injectivity estimate is needed only at the marked point on its last slice.
A single cutoff arranges both bounds on the same sequence of actual rescalings.
-/

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Bundle Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) (A : ℝ) (hA : 0 < A)

include hM hpos in
/-- After one finite prefix, the rescaled metrics satisfy both input bounds in
terminal-time compactness, throughout the prescribed slab and at its marked last slice. -/
theorem recordFlowSeq_bounds :
    ∃ (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j),
      let X := recordFlowSeq hT P hD Q hsel A hA N hN
      (∀ i s, s ∈ Icc (-A) 0 → ∀ x, (X.term i).rmNormSq s x ≤ (100 : ℝ) ^ 2) ∧
        TerminalBasepointInjectivity X := by
  obtain ⟨N₁, hwindow⟩ := hsel.2.2.2.1 A
  obtain ⟨ρ, hρ, N₂, hinj⟩ := eventually_record_exp_injective hT hM hpos P hD Q hsel
  let N := max N₁ N₂
  have hN (j : ℕ) (hj : N ≤ j) := hwindow j ((le_max_left N₁ N₂).trans hj)
  refine ⟨N, hN, recordFlowSeq_curvature_bound hT P hD Q hsel A hA N hN hM hpos, ρ, hρ, ?_⟩
  intro i
  exact hinj (N + i) ((le_max_right N₁ N₂).trans (Nat.le_add_right N i))

include hM hpos in
/-- The record rescalings have a complete pointed smooth limit on every shorter
closed interval. The same tail serves every choice of the shorter interval. -/
theorem recordFlowSeq_compactness :
    ∃ (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j),
      let X := recordFlowSeq hT P hD Q hsel A hA N hN
      ∀ (a : ℝ) (ha : 0 < a), a < A → Nonempty (TerminalTimeLimit X a ha) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨N, hN, hcurv, hinj⟩ := recordFlowSeq_bounds hT hM hpos P hD Q hsel A hA
  refine ⟨N, hN, ?_⟩
  intro X a ha haA
  exact terminal_time_compactness X ha haA
    Subset.rfl Subset.rfl (fun _ => hM.1) (fun _ => hM.2.1) ⟨100 ^ 2, hcurv⟩ hinj

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

section

/-! # Curvature at a point under terminal-time convergence

At a point in a comparison chart, the metric, its first two covariant derivatives,
and its inverse determine scalar curvature and the squared norm of Ricci. Smooth
convergence supplies these data also on the terminal slice.
-/

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem tendsto_ricciNormSq_of_metric_convergence [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (f : ℕ → SmoothRiemannianMetric I M) (g R : SmoothRiemannianMetric I M) (x : M)
    (h₀ : MetricCPConvergenceOn {x} 0 f g R) (h₂ : MetricCPConvergenceOn {x} 2 f g R) :
    Tendsto (fun i => normSq0S (I := I) (f i) x 2 (metricRicci (f i) x)) atTop
      (𝓝 (normSq0S (I := I) g x 2 (metricRicci g x))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, hc, hcBound⟩ := metric_lower_on (isCompact_singleton (x := x)) g R
  have hquad := h₀.eventually_quadratic_bounds isCompact_singleton
    (show 0 < (1 / 2 : ℝ) by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hquad
  obtain ⟨N₂, hN₂⟩ := h₂ 1 zero_lt_one
  let N := max N₀ N₂
  let b := fun q => metricCovDerivNorm q g R x
  let B := max 0 (max (b 0) (max (b 1) (b 2))) + 1
  have hB (q : ℕ) (hq : q ≤ 2) : b q ≤ B - 1 := by
    dsimp only [B]
    interval_cases q <;> grind
  have hjet (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ i ≥ n, ∀ q ≤ 2,
      metricDerivNorm q (f i) g R x < ε := by
    obtain ⟨n, hn⟩ := h₂ ε hε
    exact ⟨n, fun i hi q hq =>
      (derivNorm_le_sup isCompact_singleton hq (f i) g R (mem_singleton x)).trans_lt (hn i hi)⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  apply Perelman.KappaSolutions.tendsto_metricRicciNormSq_of_jetConvergence R x
    (fun i => f (i + N)) g (c / 2) B (by positivity) (by dsimp [B]; positivity)
  · intro i ξ
    have hi := hN₀ (i + N) ((le_max_left _ _).trans (Nat.le_add_left _ _)) x (mem_singleton x) ξ
    linarith [hcBound x (mem_singleton x) ξ, hi.1]
  · intro ξ
    have hpos := metric_inner_self_nonneg R x ξ
    nlinarith [hcBound x (mem_singleton x) ξ]
  · intro i q hq
    have hsmall := (derivNorm_le_sup isCompact_singleton hq (f (i + N)) g R
      (mem_singleton x)).trans_lt (hN₂ _ ((le_max_right _ _).trans (Nat.le_add_left _ _)))
    have he := covNorm_le_add q (f (i + N)) g R x
    have h := hB q hq
    dsimp only [b] at h
    linarith
  · intro q hq
    have h := hB q hq
    dsimp only [b] at h
    linarith
  · intro ε hε
    obtain ⟨n, hn⟩ := hjet ε hε
    exact ⟨n, fun i hi => hn _ (hi.trans (Nat.le_add_right _ _))⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a}

private theorem patch_metric_convergence (L : TerminalTimeLimit X a ha)
    (k : ℕ) (z : L.pullbacks.patch k) {t : ℝ} (ht : t ∈ Icc (-a) 0) (q : ℕ) :
    MetricCPConvergenceOn {z} q (fun i => (L.pullbacks.pullback k i).base.metric t)
      ((L.metric t).restrictOpen (L.pullbacks.patch k))
      (L.limit.metric.restrictOpen (L.pullbacks.patch k)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := L.pullbacks.convergence k {z} isCompact_singleton q ε hε
  exact ⟨n, fun i hi => hn i hi t ht⟩

/-- The scalar curvature of the comparison metrics converges at each point of a
fixed comparison ball, including at the terminal time. -/
theorem TerminalTimeLimit.tendsto_patch_scalar [I.Boundaryless] (L : TerminalTimeLimit X a ha)
    (k : ℕ) (z : L.pullbacks.patch k) {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    Tendsto (fun i => metricScalarAt (I := I) ((L.pullbacks.pullback k i).base.metric t) z) atTop
      (𝓝 (metricScalarAt (I := I) ((L.metric t).restrictOpen (L.pullbacks.patch k)) z)) := by
  let : SigmaCompactSpace (L.pullbacks.patch k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (L.pullbacks.patch k).isOpen)
  exact ((patch_metric_convergence L k z ht 2).tendstoUniformlyOn_metricScalarAt
    isCompact_singleton).tendsto_at (mem_singleton z)

/-- The squared Ricci norm is a continuous function of the same two metric derivatives
and inverse metric at the point. -/
theorem TerminalTimeLimit.tendsto_patch_ricciNormSq [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)] (L : TerminalTimeLimit X a ha)
    (k : ℕ) (z : L.pullbacks.patch k) {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    let g := (L.metric t).restrictOpen (L.pullbacks.patch k)
    Tendsto (fun i => let f := (L.pullbacks.pullback k i).base.metric t
      normSq0S (I := I) f z 2 (metricRicci f z)) atTop
        (𝓝 (normSq0S (I := I) g z 2 (metricRicci g z))) := by
  let : SigmaCompactSpace (L.pullbacks.patch k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (L.pullbacks.patch k).isOpen)
  exact tendsto_ricciNormSq_of_metric_convergence _ _ _ z
    (patch_metric_convergence L k z ht 0) (patch_metric_convergence L k z ht 2)

end DifferentialGeometry.PDE.RicciFlow

end

section

/-! # Curvature at the images of the pointed comparison embeddings

On each comparison ball the flow used for convergence is the pullback of an
actual sequence member. At the limit mark the comparison map takes that point
exactly to the mark of that member.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter Bundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

namespace TerminalTimeLimit

variable (L : TerminalTimeLimit X a ha)

/-- The original sequence index used for a given member of the comparison ball's tail. -/
def patchIndex (k i : ℕ) : ℕ := L.subseq (L.pullbacks.subseq (i + L.pullbacks.offset k))

theorem patchIndex_strictMono (k : ℕ) : StrictMono (L.patchIndex k) :=
  L.strictMono.comp (L.pullbacks.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h _))

/-- The restriction of the actual pointed comparison embedding to the ball. -/
def patchMap (k i : ℕ) : L.pullbacks.patch k → (X.term (L.patchIndex k i)).M :=
  fun z => L.maps.map (L.pullbacks.subseq (i + L.pullbacks.offset k)) z

theorem patchMap_isLocalDiffeomorph (k i : ℕ) : IsLocalDiffeomorph I I ∞ (L.patchMap k i) := by
  let j := L.pullbacks.subseq (i + L.pullbacks.offset k)
  exact isLocalDiffeomorph_restrict_open (L.pullbacks.patch k)
    (fun z => (L.maps.partialDiffeomorph j).isLocalDiffeomorphAt I I ∞
      (L.pullbacks.domain k i z.property))

theorem patchMetric_eq_localPullMetric (k i : ℕ) (t : ℝ) :
    (L.pullbacks.pullback k i).base.metric t =
      localPullMetric ((X.term (L.patchIndex k i)).S.base.metric t) (L.patchMap k i)
        (L.patchMap_isLocalDiffeomorph k i) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner]
  exact L.pullbacks.inner_eq k i t x v w

variable [I.Boundaryless]

theorem patch_scalar_eq (k i : ℕ) (t : ℝ) (z : L.pullbacks.patch k) :
    metricScalarAt ((L.pullbacks.pullback k i).base.metric t) z =
      (X.term (L.patchIndex k i)).S.scalar t (L.patchMap k i z) := by
  rw [L.patchMetric_eq_localPullMetric]
  exact metricScalarAt_localPull _ _ _ _

theorem patch_ricciNormSq_eq (k i : ℕ) (t : ℝ) (z : L.pullbacks.patch k) :
    let g := (L.pullbacks.pullback k i).base.metric t
    normSq0S g z 2 (metricRicci g z) = ricciNorm (X.term (L.patchIndex k i)).S t
      (L.patchMap k i z) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g := (X.term (L.patchIndex k i)).S.base.metric t
  let f := L.patchMap k i
  let hf := L.patchMap_isLocalDiffeomorph k i
  dsimp only
  rw [L.patchMetric_eq_localPullMetric]
  exact Geometry.Tensor.normSq0S_iterCov_localPullMetric g f hf
    (metricRicci (localPullMetric g f hf)) (metricRicci g)
    (fun y v => Geometry.Tensor.metricRicciAt_localPullMetric g f hf y v) 0 z

/-- Scalar curvature at the images of a fixed limit point converges to its intrinsic
value on the limit. Smooth convergence is measured after pulling back to one ball. -/
theorem tendsto_source_scalar (k : ℕ) (z : L.pullbacks.patch k) {t : ℝ}
    (ht : t ∈ Icc (-a) 0) :
    Tendsto (fun i => (X.term (L.patchIndex k i)).S.scalar t (L.patchMap k i z)) atTop
      (𝓝 (metricScalarAt (L.metric t) (z : L.limit.M))) := by
  have h := L.tendsto_patch_scalar k z ht
  simpa only [L.patch_scalar_eq, metricScalarAt_restrictOpen] using h

/-- The squared Ricci norm has the same limit when evaluated at the corresponding
points of the original flows, using their own metrics. -/
theorem tendsto_source_ricciNormSq [NeZero (Module.finrank ℝ E)] (k : ℕ)
    (z : L.pullbacks.patch k) {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    Tendsto (fun i => ricciNorm (X.term (L.patchIndex k i)).S t (L.patchMap k i z)) atTop
      (𝓝 (normSq0S (L.metric t) (z : L.limit.M) 2 (metricRicci (L.metric t) (z : L.limit.M)))) := by
  let : SigmaCompactSpace (L.pullbacks.patch k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (L.pullbacks.patch k).isOpen)
  let S : SolutionOn (I := I) (M := L.limit.M)
      (RealTimeInterval.closed (-a) 0 (neg_nonpos.mpr ha.le)) := { base.metric := L.metric }
  have h := L.tendsto_patch_ricciNormSq k z ht
  have hr := ricciNorm_restrictOpen (I := I) S (L.pullbacks.patch k) t z
  change normSq0S ((L.metric t).restrictOpen (L.pullbacks.patch k)) z 2
    (metricRicci ((L.metric t).restrictOpen (L.pullbacks.patch k)) z) =
      normSq0S (L.metric t) (z : L.limit.M) 2 (metricRicci (L.metric t) (z : L.limit.M)) at hr
  simpa only [L.patch_ricciNormSq_eq, hr] using h

/-- The comparison embeddings preserve the marks exactly, so normalization there
passes to the terminal metric. -/
theorem marked_scalar_eq_of_normalized
    (hmark : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1) :
    metricScalarAt (L.metric 0) L.limit.basepoint = 1 := by
  obtain ⟨k, hk⟩ := L.pullbacks.cover L.limit.basepoint
  let z : L.pullbacks.patch k := ⟨L.limit.basepoint, hk⟩
  have h := L.tendsto_source_scalar k z (t := 0) ⟨neg_nonpos.mpr ha.le, le_rfl⟩
  have hp (i : ℕ) : L.patchMap k i z = (X.term (L.patchIndex k i)).basepoint :=
    L.maps.basepoint_map (L.pullbacks.subseq (i + L.pullbacks.offset k))
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (metricScalarAt (L.metric 0)
      L.limit.basepoint)) := by simpa only [hp, hmark] using h
  exact tendsto_nhds_unique hc tendsto_const_nhds

end TerminalTimeLimit

namespace HamiltonPositiveRicci

variable [CompleteSpace E] [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- The normalization of the actual record rescalings gives scalar curvature
one at the marked point of any terminal-time limit of these rescalings. -/
theorem recordLimit_marked_scalar_one
    {T : ℝ} (hT : 0 < T) {g₀ : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)
    (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha) :
    metricScalarAt (L.metric 0) L.limit.basepoint = 1 :=
  L.marked_scalar_eq_of_normalized (recordFlowSeq_marked_scalar_one hT P hD Q hsel A hA N hN)

end HamiltonPositiveRicci

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Hamilton pinching at every point of the terminal limit

At a scalar-curvature record, the rescaled trace-free Ricci defect has a bound
that depends only on the record index. Consequently it tends to zero along an
arbitrary sequence of points in any subsequence of the terminal slices.
-/

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Bundle Filter Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)

include hM hpos hD in
/-- Hamilton's improved pinching sends the squared trace-free Ricci norm to zero
along any choice of points on a subsequence of the rescaled terminal slices. -/
theorem record_traceFreeRicci_tendsto_zero {j : ℕ → ℕ} (hj : StrictMono j) (y : ℕ → M) :
    Tendsto (fun i =>
      let S := hamiltonRescaledSolution P Q hsel (j i)
      traceFreeRicciNormSq S.scalar (ricciNorm S) 0 (y i)) atTop (𝓝 0) := by
  have hscalar := hamilton_scalar_positive hT hM g₀ hpos P hD
  have hpinch := hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  obtain ⟨ε, C, hε, _, _, hbound⟩ :=
    hamilton_rescaled_tracefree_ricci_norm_sq_at_zero_bound P Q hsel hscalar hpinch
  have hscale := (hamilton_blowup_scale_tendsto_at_top hT P hD Q hsel).comp hj.tendsto_atTop
  have hupper : Tendsto (fun i => C * hamiltonBlowupScale P Q (j i) ^ (-ε)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun i => hamiltonBlowupScale P Q (j i) ^ (-ε)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hε).comp hscale
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro i
    exact trace_free_ricci_norm_sq_nonneg (hamiltonRescaledSolution P Q hsel (j i))
      (fun _ _ => hM.2.2.2) 0 (y i)
  · exact fun i => hbound (j i) (y i)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

include hM hpos in
/-- The squared trace-free Ricci norm vanishes at every point of the time-zero
limit. The comparison image of that point may vary freely with the record. -/
theorem recordLimit_traceFreeRicciNormSq_eq_zero (A : ℝ) (hA : 0 < A)
    (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a}
    (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha) (x : L.limit.M) :
    Tensor0SBundle.normSq0S (I := I) (L.metric 0) x 2 (metricRicci (L.metric 0) x) -
      metricScalarAt (L.metric 0) x ^ 2 / 3 = 0 := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨k, hx⟩ := L.pullbacks.cover x
  let z : L.pullbacks.patch k := ⟨x, hx⟩
  have ht : (0 : ℝ) ∈ Icc (-a) 0 := ⟨neg_nonpos.mpr ha.le, le_rfl⟩
  have hscalar := L.tendsto_source_scalar k z ht
  have hric := L.tendsto_source_ricciNormSq k z ht
  let j := fun i => N + L.patchIndex k i
  have hj : StrictMono j := fun _ _ hij => Nat.add_lt_add_left (L.patchIndex_strictMono k hij) N
  let y := fun i => (L.patchMap k i z : M)
  have hdecay := record_traceFreeRicci_tendsto_zero hT hM hpos P hD Q hsel hj y
  have hconv : Tendsto (fun i =>
      let S := hamiltonRescaledSolution P Q hsel (j i)
      traceFreeRicciNormSq S.scalar (ricciNorm S) 0 (y i)) atTop
      (𝓝 (Tensor0SBundle.normSq0S (I := I) (L.metric 0) x 2 (metricRicci (L.metric 0) x) -
        metricScalarAt (L.metric 0) x ^ 2 / 3)) :=
    hric.sub ((hscalar.pow 2).div_const 3)
  exact tendsto_nhds_unique hconv hdecay

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

section

/-! # The squared norm of trace-free Ricci in dimension three

Subtracting one third of the scalar curvature times the metric removes the trace.
The squared norm of the resulting covariant tensor is the scalar quantity controlled
by Hamilton's pinching estimate.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The orthogonal trace decomposition for the Ricci tensor of a three-dimensional metric. -/
theorem normSq_traceFreeRicci_three (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 2 (metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x) =
      normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 := by
  rw [normSq0S_sub_smul_metricTensor0S, hdim]
  change _ - 2 * (_ / 3) * metricScalarAt g x + _ = _
  push_cast
  ring

/-- Zero scalar defect forces the trace-free Ricci tensor itself to vanish at the point. -/
theorem traceFreeRicci_eq_zero_of_defect_eq_zero (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 = 0) :
    metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0 :=
  (normSq0S_eq_zero_iff g x 2 _).mp ((normSq_traceFreeRicci_three hdim g x).trans h)

end DifferentialGeometry.Geometry.Curvature

end

section

/-! # The terminal slice of a limit of Hamilton's curvature records

The marked point retains its scalar normalization. The pinching bound is global on
each rescaled slice, so its limit forces the trace-free Ricci tensor to vanish at
every point, including points away from the mark.
-/

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) (A : ℝ) (hA : 0 < A)

include hM hpos in
/-- On the terminal slice of any pointed limit of the record rescalings, scalar
curvature is one at the mark and the trace-free Ricci tensor is zero at every point. -/
theorem recordLimit_mark_and_traceFreeRicci
    (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha) :
    metricScalarAt (L.metric 0) L.limit.basepoint = 1 ∧
      ∀ x : L.limit.M, metricRicci (L.metric 0) x -
        (metricScalarAt (L.metric 0) x / 3) • metricTensor0S (L.metric 0) x = 0 := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  refine ⟨recordLimit_marked_scalar_one hT P hD Q hsel A hA N hN L, fun x => ?_⟩
  apply traceFreeRicci_eq_zero_of_defect_eq_zero hM.2.2.2
  exact recordLimit_traceFreeRicciNormSq_eq_zero hT hM hpos P hD Q hsel A hA N hN L x

include hM hpos in
/-- Apply terminal-time compactness to the records and retain both curvature
conclusions on the very same limit. -/
theorem exists_recordLimit_mark_and_traceFreeRicci :
    ∃ (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j),
      ∀ (a : ℝ) (ha : 0 < a), a < A →
        ∃ L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha,
          metricScalarAt (L.metric 0) L.limit.basepoint = 1 ∧
          ∀ x : L.limit.M, metricRicci (L.metric 0) x -
            (metricScalarAt (L.metric 0) x / 3) • metricTensor0S (L.metric 0) x = 0 := by
  obtain ⟨N, hN, hlimits⟩ := recordFlowSeq_compactness hT hM hpos P hD Q hsel A hA
  refine ⟨N, hN, fun a ha haA => ?_⟩
  obtain ⟨L⟩ := hlimits a ha haA
  exact ⟨L, recordLimit_mark_and_traceFreeRicci hT hM hpos P hD Q hsel A hA N hN L⟩

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

section

/-! # The Einstein factor in the three-dimensional limit

Contracting the derivative of `Ric = (R / 3) g` gives `div Ric = dR / 3`.
The contracted second Bianchi identity gives `div Ric = dR / 2`.
Thus the differential of the scalar curvature vanishes. On a connected
boundaryless manifold, its value at the marked point determines it everywhere.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension three, the contracted second Bianchi identity forces `dR = 0`
when trace-free Ricci vanishes throughout the manifold. -/
theorem differential_metricScalar_eq_zero_of_traceFreeRicci_eq_zero
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (hEin : ∀ y, metricRicci g y - (metricScalarAt g y / 3) • metricTensor0S g y = 0)
    (x : M) (X : TangentSpace I x) :
    differential1FormFun (I := I) (metricScalarAt g) x (fun _ : Fin 1 => X) = 0 := by
  have hRic (y : M) (v w : TangentSpace I y) :
      metricRicciAt g y (vec2 (I := I) v w) = (metricScalarAt g y / 3) * g.inner y v w := by
    rw [← metricRicci_apply g y, sub_eq_zero.mp (hEin y), Tensor0SSpace.smul_apply,
      metricTensor0S_apply]
    rfl
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis g x
  let b := basis.reindex (finCongr hdimT)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [b, horth]
  exact dScalar_zero_ein3_at g b _ (metricInverseInBasis_of_orthonormal g b hb) hRic X

/-- On a connected boundaryless three-manifold, the marked normalization fixes
the constant scalar curvature of the Einstein metric. -/
theorem metricScalar_eq_one_of_traceFreeRicci_eq_zero [I.Boundaryless] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (hEin : ∀ y, metricRicci g y - (metricScalarAt g y / 3) • metricTensor0S g y = 0)
    (p : M) (hmark : metricScalarAt g p = 1) (x : M) :
    metricScalarAt g x = 1 := by
  obtain ⟨R, hR⟩ := metricScalar_const_of_dScalar_zero g
    (differential_metricScalar_eq_zero_of_traceFreeRicci_eq_zero hdim g hEin)
  calc
    metricScalarAt g x = R := hR x
    _ = metricScalarAt g p := (hR p).symm
    _ = 1 := hmark

end DifferentialGeometry.Geometry.Curvature

end

section

/-! # Sectional curvature of a three-dimensional Einstein metric

When the trace-free Ricci tensor vanishes at a point, the three-dimensional
curvature identity gives the numerator of sectional curvature as the scalar
curvature divided by six times the Gram determinant of the spanning pair.
Linear independence makes this determinant positive, so it can be canceled.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension three, a point with zero trace-free Ricci tensor has sectional
curvature `R/6` on every two-plane through it. -/
theorem sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (x : M)
    (hRic : metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature g x v w = metricScalarAt g x / 6 := by
  have hEin (u z : TangentSpace I x) :
      metricRicciAt g x (vec2 (I := I) u z) = (metricScalarAt g x / 3) * g.inner x u z := by
    have h := congrArg (fun S : Tensor02At (I := I) (M := M) x => S (vec2 (I := I) u z))
      (sub_eq_zero.mp hRic)
    simpa [Tensor0SSpace.smul_apply, metricTensor0S_apply, vec2, smul_eq_mul] using h
  have hden := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
  rw [Riemannian.sectionalCurvatureDenominator_def] at hden
  rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div]
  apply (div_eq_iff hden.ne').mpr
  rw [pow_two]
  exact metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein g x hdim hEin v w

end DifferentialGeometry.Geometry.Curvature

end

section

/-! # Roundness of the terminal slice of Hamilton's record limit -/

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) (A : ℝ) (hA : 0 < A)

include hM hpos in
/-- Every pointed terminal limit of the record rescalings has scalar curvature one
and sectional curvature one sixth on every tangent two-plane at time zero. -/
theorem recordLimit_scalar_and_sectional
    (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha) :
    (∀ x : L.limit.M, metricScalarAt (L.metric 0) x = 1) ∧
      ∀ (x : L.limit.M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Geometry.Riemannian.sectionalCurvature (L.metric 0) x v w = 1 / 6 := by
  let : I.Boundaryless := hM.2.2.1
  let : ConnectedSpace L.limit.M := L.connected
  obtain ⟨hmark, hEin⟩ := recordLimit_mark_and_traceFreeRicci hT hM hpos P hD Q hsel A hA N hN L
  have hscalar := metricScalar_eq_one_of_traceFreeRicci_eq_zero hM.2.2.2
    (L.metric 0) hEin L.limit.basepoint hmark
  refine ⟨hscalar, fun x v w hvw => ?_⟩
  rw [sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero hM.2.2.2
    (L.metric 0) x (hEin x) v w hvw, hscalar x]

include hM hpos in
/-- Terminal compactness supplies a record limit with both curvature conclusions
on the same time-zero slice. -/
theorem exists_recordLimit_scalar_and_sectional :
    ∃ (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j),
      ∀ (a : ℝ) (ha : 0 < a), a < A →
        ∃ L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha,
          (∀ x : L.limit.M, metricScalarAt (L.metric 0) x = 1) ∧
            ∀ (x : L.limit.M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
              Geometry.Riemannian.sectionalCurvature (L.metric 0) x v w = 1 / 6 := by
  obtain ⟨N, hN, hlimits⟩ := recordFlowSeq_compactness hT hM hpos P hD Q hsel A hA
  refine ⟨N, hN, fun a ha haA => ?_⟩
  obtain ⟨L⟩ := hlimits a ha haA
  exact ⟨L, recordLimit_scalar_and_sectional hT hM hpos P hD Q hsel A hA N hN L⟩

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

section

/-! # Compactness of Hamilton's round terminal limit -/

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) (A : ℝ) (hA : 0 < A)

include hM hpos in
/-- The terminal slice is complete and has Ricci curvature one third of its metric.
Bonnet–Myers at curvature scale one sixth makes the whole limit compact. -/
theorem recordLimit_compactSpace
    (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha) :
    CompactSpace L.limit.M := by
  let : I.Boundaryless := hM.2.2.1
  have hdim : Module.finrank ℝ E = 3 := hM.2.2.2
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hscalar, _⟩ := recordLimit_scalar_and_sectional hT hM hpos P hD Q hsel A hA N hN L
  obtain ⟨_, hEin⟩ := recordLimit_mark_and_traceFreeRicci hT hM hpos P hD Q hsel A hA N hN L
  apply PointedRiemannianManifold.compact_of_ricci
    (P := { L.limit with metric := L.metric 0 }) L.connected (by omega)
    (show 0 < (1 / 6 : ℝ) by norm_num) _ (L.complete 0 ⟨neg_nonpos.mpr ha.le, le_rfl⟩)
  intro x v
  rw [← metricRicciAt_apply_eq_ricciTensor]
  have h := congrArg (fun S : Tensor02At (I := I) (M := L.limit.M) x => S (vec2 (I := I) v v))
    (sub_eq_zero.mp (hEin x))
  have hRic : metricRicciAt (L.metric 0) x (vec2 (I := I) v v) =
      1 / 3 * (L.metric 0).inner x v v := by
    simpa [hscalar, Tensor0SSpace.smul_apply, metricTensor0S_apply, vec2, smul_eq_mul] using h
  rw [hRic, hdim]
  norm_num

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

section

/-! # Subsequences of scalar-curvature records -/

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Filter
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g₀ : SmoothRiemannianMetric I M} (P : HamiltonFiniteTimeFlow (I := I) g₀)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)

/-- Reindex a sequence of Hamilton's marked points and times together. -/
def HamiltonBlowup.reindex {S : Type*} (Q : HamiltonBlowup S) (f : ℕ → ℕ) : HamiltonBlowup S :=
  ⟨Q.point ∘ f, Q.time ∘ f⟩

include hsel in
/-- All the scalar record conditions survive an index map tending to infinity.
In particular every subsequence admits the same compactness argument. -/
theorem hamiltonBlowupPointSelection_reindex {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    hamiltonBlowupPointSelection P (Q.reindex f) := by
  refine ⟨fun i => hsel.1 (f i), fun i => hsel.2.1 (f i), fun i => hsel.2.2.1 (f i), ?_,
    fun i => hsel.2.2.2.2.1 (f i), fun i => hsel.2.2.2.2.2 (f i)⟩
  intro b
  obtain ⟨N, hN⟩ := hsel.2.2.2.1 b
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop N))
  exact ⟨n, fun i hi => hN (f i) (hn i hi)⟩
-- End of hamiltonBlowupPointSelection_reindex

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

section

/-! # Global comparison maps on a compact terminal limit -/

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- If the terminal limit is compact and the sequence manifolds are connected,
every sufficiently late comparison embedding is a global pointed diffeomorphism.
Its value at each point agrees with the map used to compare the flows. -/
theorem TerminalTimeLimit.eventually_global_comparison
    {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit X a ha)
    (hcompact : CompactSpace L.limit.M) (hconnected : ∀ j, ConnectedSpace (X.term j).M) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      L.comparisonMaps.source k = Set.univ ∧ L.comparisonMaps.target k = Set.univ ∧
      ∃ e : L.limit.M ≃ₘ⟮I, I⟯ (X.term (L.subseq (L.pullbacks.subseq k))).M,
        (∀ x, e x = L.comparisonMaps.map k x) ∧
        e L.limit.basepoint = (X.term (L.subseq (L.pullbacks.subseq k))).basepoint := by
  obtain ⟨k₀, hglobal⟩ := Perelman.KappaSolutions.compactLimit_eventually_globalizes
    L.comparisonMaps hcompact (fun k => hconnected (L.subseq (L.pullbacks.subseq k)))
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hsource, htarget, e, he, _, hmark, _⟩ := hglobal k hk
  exact ⟨hsource, htarget, e, he, hmark⟩

end DifferentialGeometry.PDE.RicciFlow

end

section

/-! # Sectional curvature and trace-free Ricci in dimension three

An orthonormal three-frame specifies both the plane and its unit normal. All
quantities use the same metric at the same point.
-/

open Bundle
open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Removing the scalar part of Ricci subtracts one third of the squared scalar
curvature from its squared Hilbert–Schmidt norm in dimension three. -/
theorem normSq_traceFreeRicci_eq_in_dimension_three
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    normSq0S g x 2 (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) =
      normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 / 3 := by
  have hdim' : Module.finrank ℝ E = 3 := hdim
  change normSq0S g x 2
    (metricRicciAt g x - (metricScalarAt g x / 3) • Operator.metricTensor0S g x) = _
  rw [normSq0S_sub_smul_metricTensor0S, hdim', ← metricScalarAt_def]
  push_cast
  ring

variable [T2Space M]

/-- With the full covariant four-tensor norm, the three-dimensional identity is
|Rm|² = 4 |Ric|² − R². -/
theorem normSq_riemann_eq_four_mul_normSq_ricci_sub_scalar_sq
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    normSq0S g x 4 (metricRm04At g x) =
      4 * normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 := by
  obtain ⟨e, u, v, w, he, hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  let a := (v + w) / 2
  let b := (u + w) / 2
  let c := (u + v) / 2
  change RicciDiagAt (metricRicciAt g x) (metricScalarAt g x) a b c e at hdiag
  have hneg : RicciDiagAt (-(metricRicciAt g x)) (-(metricScalarAt g x)) (-a) (-b) (-c) e := by
    constructor
    · rw [hdiag.1]
      unfold ricciEigenScalar3
      ring
    · intro i j
      change -ricciCompAt e (metricRicciAt g x) i j = ricciDiag3 (-a) (-b) (-c) i j
      rw [hdiag.2 i j]
      fin_cases i <;> fin_cases j <;> simp [ricciDiag3]
  have htrace := metricRiemannFromRicci3DTraceDataAt g x e he
  rw [normSq0S_four_eq_standardRmNormSq3 he, standardRmNormSq3_at htrace hneg,
    normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e he a b c hdiag, hdiag.1]
  unfold rmSecNormSq3 sec12Ric3 sec13Ric3 sec23Ric3 ricciEigenNormSq3 ricciEigenScalar3
  ring

/-- Nonnegative Ricci curvature therefore bounds the full squared curvature
norm by three times the squared scalar curvature. -/
theorem normSq_riemann_le_three_mul_scalar_sq_of_ricci_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hRic : RicciNonnegAt (metricRicciAt g x)) :
    normSq0S g x 4 (metricRm04At g x) ≤ 3 * (metricScalarAt g x) ^ 2 := by
  obtain ⟨e, u, v, w, he, hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  let a := (v + w) / 2
  let b := (u + w) / 2
  let c := (u + v) / 2
  change RicciDiagAt (metricRicciAt g x) (metricScalarAt g x) a b c e at hdiag
  have hpos (i : Fin 3) : 0 ≤ ricciDiag3 a b c i i := by
    rw [← hdiag.2 i i, ricciCompAt_apply]
    exact hRic (e i)
  have ha : 0 ≤ a := by simpa [ricciDiag3] using hpos 0
  have hb : 0 ≤ b := by simpa [ricciDiag3] using hpos 1
  have hc : 0 ≤ c := by simpa [ricciDiag3] using hpos 2
  rw [normSq_riemann_eq_four_mul_normSq_ricci_sub_scalar_sq g x hdim,
    normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e he a b c hdiag, hdiag.1]
  linarith only [ricciEigenNormSq3_le_scalar_sq_of_nonnegative a b c ha hb hc]

variable [I.Boundaryless]

/-- Half the scalar curvature counts each coordinate plane once. Subtracting
Ricci curvature in the normal direction leaves the sectional curvature of the plane. -/
theorem sectionalCurvature_eq_half_scalar_sub_ricci_normal
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    sectionalCurvature g x (b 0) (b 1) = metricScalarAt g x / 2 - ricciTensor g x (b 2) (b 2) := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis b
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x (b 0) (b 1)
    (hb 0 0) (hb 1 1) (hb 0 1), metricRm04StdAt_eq_ricci3 g x hdim]
  have inner_b (i j : Fin 3) : g.inner x (b i) (b j) = if i = j then 1 else 0 := hb i j
  norm_num [inner_b, metricRicciAt_apply_eq_ricciTensor]
  linarith

/-- Subtracting one sixth of the scalar curvature from the curvature of any
two-plane gives an error bounded by the Hilbert–Schmidt norm of trace-free Ricci. -/
theorem abs_sectionalCurvature_sub_sixth_scalar_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    |sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6| ≤
      Real.sqrt (normSq0S g x 2
        (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x)) := by
  let v := b 2
  have hv : g.inner x v v = 1 := hb 2 2
  have hslots : vec2 v v = fun _ : Fin 2 => v := by
    funext j
    fin_cases j <;> rfl
  have h := abs_apply_le_sqrt_normSq0S g x 2 b hb
    (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) (vec2 v v)
  change |metricRicciAt g x (vec2 v v) -
    (metricScalarAt g x / 3) * metricTensorField g x (vec2 v v)| ≤ _ at h
  rw [metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply, hslots] at h
  simp only [hv, Real.sqrt_one, Finset.prod_const_one, mul_one] at h
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  convert h using 1
  rw [← abs_neg]
  congr 1
  dsimp [v]
  ring

/-- In a Ricci eigenframe the unit normal determines the curvature of any plane. -/
theorem sectionalCurvature_eq_half_scalar_sub_sum_normal_components
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (eigenvalue : Fin 3 → ℝ)
    (hdiag : ∀ i j, ricciTensor g x (e i) (e j) = if i = j then eigenvalue i else 0) :
    sectionalCurvature g x (b 0) (b 1) =
      metricScalarAt g x / 2 - ∑ i, eigenvalue i * (e.repr (b 2) i) ^ 2 := by
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  congr 1
  let v := b 2
  let a := e.repr v
  change ricciTensor g x v v = ∑ i, eigenvalue i * (a i) ^ 2
  have hv : ∑ i, a i • e i = v := e.sum_repr v
  calc
    ricciTensor g x v v =
        ricciTensor g x (∑ i, a i • e i) (∑ i, a i • e i) := by rw [hv]
    _ = ∑ i, eigenvalue i * (a i) ^ 2 := by
      simp only [map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, hdiag]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_ite, pow_two]
      ring

/-- Rotate the normal between the last two directions of a Ricci eigenframe. -/
theorem sectionalCurvature_eq_half_scalar_sub_tilted_normal
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (eigenvalue : Fin 3 → ℝ)
    (hdiag : ∀ i j, ricciTensor g x (e i) (e j) = if i = j then eigenvalue i else 0)
    (θ : ℝ) (hnormal : b 2 = Real.sin θ • e 1 + Real.cos θ • e 2) :
    sectionalCurvature g x (b 0) (b 1) =
      metricScalarAt g x / 2 - (eigenvalue 1 * Real.sin θ ^ 2 + eigenvalue 2 * Real.cos θ ^ 2) := by
  rw [sectionalCurvature_eq_half_scalar_sub_sum_normal_components g x b hb e eigenvalue hdiag,
    Fin.sum_univ_three, hnormal]
  simp

end DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Complete an orthonormal pair for the given Riemannian metric to a tangent frame.
The last vector is a unit normal to the given plane. -/
theorem exists_orthonormal_three_frame_of_pair
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    ∃ B : Module.Basis (Fin 3) ℝ (TangentSpace I x),
      B 0 = v ∧ B 1 = w ∧
        ∀ i j : Fin 3, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
  let fiber := (tangentMetricData g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := fiber.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ fiber.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ _ _ _ _ fiber.toCore.toCore
  have inner_eq (a c : TangentSpace I x) : Inner.inner ℝ a c = g.inner x a c :=
    (MetricFiberData.toCore_inner fiber a c).trans ((tangentMetricData g x).inner_eq a c)
  let pair : Fin 3 → TangentSpace I x := ![v, w, 0]
  let slots : Set (Fin 3) := {0, 1}
  have orth : Orthonormal ℝ (slots.domRestrict pair) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [inner_eq]
    rcases hi with h | h <;> rcases hj with h' | h' <;> subst i <;> subst j <;>
      norm_num [Set.domRestrict, pair, Subtype.ext_iff, hv, hw, hvw, g.symm x w v]
  obtain ⟨frame, hframe⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
      (by simpa using hdim) orth
  refine ⟨frame.toBasis, hframe 0 (by decide), hframe 1 (by decide), ?_⟩
  intro i j
  change g.inner x (frame i) (frame j) = _
  rw [← inner_eq, frame.inner_eq_ite]

variable [I.Boundaryless] [T2Space M]

/-- A lower quadratic-form bound on Ricci gives both sharp sectional bounds in
dimension three, for any linearly independent pair spanning the plane. -/
theorem sectionalCurvature_bounds_of_ricci_pinching
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    {ε : ℝ} (hRic : ∀ z : TangentSpace I x,
      ε * metricScalarAt g x * g.inner x z z ≤ ricciTensor g x z z)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    (2 * ε - 1 / 2) * metricScalarAt g x ≤ sectionalCurvature g x v w ∧
      sectionalCurvature g x v w ≤ (1 / 2 - ε) * metricScalarAt g x := by
  obtain ⟨u, q, hu, hq, huq, hcurv⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := exists_orthonormal_three_frame_of_pair g x hdim u q hu hq huq
  have hplane : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u q hu hq huq,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hcurv.symm
  have hdir (j : Fin 3) : ε * metricScalarAt g x ≤ ricciTensor g x (b j) (b j) := by
    simpa [hb j j] using hRic (b j)
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  rw [hplane, sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  constructor
  · linarith only [htrace, hdir 0, hdir 1]
  · linarith only [hdir 2]

/-- If a plane is flat at the quarter Ricci bound, tilting its unit normal by θ
into a unit tangent direction gives sectional curvature (R/4) sin² θ. -/
theorem sectionalCurvature_tilt_from_flat_plane_of_quarter_pinching
    (g : SmoothRiemannianMetric I M) (x : M)
    (hRic : ∀ z : TangentSpace I x,
      metricScalarAt g x / 4 * g.inner x z z ≤ ricciTensor g x z z)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (hflat : sectionalCurvature g x (b 0) (b 1) = 0)
    (c : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hc : OrthonormalBasisAt g x c)
    (θ : ℝ) (hnormal : c 2 = Real.sin θ • b 1 + Real.cos θ • b 2) :
    sectionalCurvature g x (c 0) (c 1) = metricScalarAt g x / 4 * Real.sin θ ^ 2 := by
  let R := metricScalarAt g x
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  have h₂ : ricciTensor g x (b 2) (b 2) = R / 2 := by
    rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb] at hflat
    dsimp [R]
    linarith
  have hdir (i : Fin 3) : R / 4 ≤ ricciTensor g x (b i) (b i) := by
    simpa [R, hb i i, delta3] using hRic (b i)
  have h₁ : ricciTensor g x (b 1) (b 1) = R / 4 := by
    change R = _ at htrace
    linarith only [htrace, h₂, hdir 0, hdir 1]
  have symm := ricciTensor_symm g x (b 2) (b 1)
  have hpol (s : ℝ) :
      0 ≤ R / 4 * (s * s) + (2 * ricciTensor g x (b 1) (b 2)) * s + 0 := by
    have h := hRic (b 1 + s • b 2)
    change R / 4 * _ ≤ _ at h
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at h
    rw [show g.inner x (b 1) (b 1) = 1 from hb 1 1,
      show g.inner x (b 2) (b 2) = 1 from hb 2 2,
      show g.inner x (b 1) (b 2) = 0 from hb 1 2,
      show g.inner x (b 2) (b 1) = 0 from hb 2 1, h₁, h₂, symm] at h
    linarith only [h]
  have hmix : ricciTensor g x (b 1) (b 2) = 0 := by
    have hd := discrim_le_zero hpol
    simp only [discrim, mul_zero, sub_zero] at hd
    nlinarith only [hd, sq_nonneg (ricciTensor g x (b 1) (b 2))]
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x c hc, hnormal]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, symm, hmix, h₁, h₂]
  change R / 2 - _ = R / 4 * _
  linear_combination -(R / 2) * (Real.sin_sq_add_cos_sq θ)

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end

section

/-! # Hamilton's pinching inequality in scalar-power form -/

set_option autoImplicit false

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- The ratio estimate, written as a pointwise bound on the squared norm of
trace-free Ricci throughout the smooth solution's actual time interval. -/
theorem exists_traceFreeRicciNormSq_le_scalar_rpow
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (1 : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    {omega : ℝ} (homega : 0 < omega) (hM : isClosedThreeManifold (I := I) (M := M))
    (g₀ : SmoothRiemannianMetric I M) (hpos : positiveRicciMetric g₀)
    (P : HamiltonFiniteTimeFlow g₀)
    (hD : P.D = RealTimeInterval.closedOpen 0 omega homega) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ t ∈ P.D.carrier, ∀ x : M,
      traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x ≤
        C * (P.S.scalar t x) ^ (2 - δ) := by
  obtain ⟨δ, C, hδ, hδ₁, hC, hratio⟩ :=
    hamilton_pinching_implies_pinch_estimate homega hM g₀ hpos P hD
  refine ⟨δ, C, hδ, hδ₁, hC, ?_⟩
  intro t ht x
  have hR := hamilton_scalar_positive homega hM g₀ hpos P hD t ht x
  have h := (div_le_iff₀ (sq_pos_of_pos hR)).mp (hratio t ht x)
  change _ ≤ (C * P.S.scalar t x ^ (-δ)) * P.S.scalar t x ^ 2 at h
  rw [mul_assoc, ← Real.rpow_two (P.S.scalar t x), ← Real.rpow_add hR] at h
  rw [show (2 : ℝ) - δ = -δ + 2 by ring]
  exact h

/-- On every rescaled record slice, the same bound controls every point and
every orthonormal three-frame, including frames which vary with the record. -/
theorem exists_uniform_record_sectional_error
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (1 : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    {omega : ℝ} (homega : 0 < omega) (hM : isClosedThreeManifold (I := I) (M := M))
    (g₀ : SmoothRiemannianMetric I M) (hpos : positiveRicciMetric g₀)
    (P : HamiltonFiniteTimeFlow g₀)
    (hD : P.D = RealTimeInterval.closedOpen 0 omega homega)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (i : ℕ) (x : M),
      let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
      ∀ (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)), OrthonormalBasisAt g x b →
        |DifferentialGeometry.Geometry.Riemannian.sectionalCurvature g x (b 0) (b 1) -
          metricScalarAt g x / 6| ≤ Real.sqrt (C * hamiltonBlowupScale P Q i ^ (-δ)) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, C, hδ, hδ₁, hC, hbound⟩ :=
    hamilton_rescaled_tracefree_ricci_norm_sq_at_zero_bound P Q hsel
      (hamilton_scalar_positive homega hM g₀ hpos P hD)
      (hamilton_pinching_implies_pinch_estimate homega hM g₀ hpos P hD)
  refine ⟨δ, C, hδ, hδ₁, hC, ?_⟩
  intro i x
  dsimp only
  intro b hb
  let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
  apply (DimensionThree.abs_sectionalCurvature_sub_sixth_scalar_le g x b hb).trans
  apply Real.sqrt_le_sqrt
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := hM.2.2.2
  rw [DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hdim]
  exact hbound i x

/-- At late records, every plane on the entire rescaled slice satisfies the
prescribed absolute error. The threshold is independent of the point and frame. -/
theorem eventually_record_sectional_error_lt
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (1 : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    {omega : ℝ} (homega : 0 < omega) (hM : isClosedThreeManifold (I := I) (M := M))
    (g₀ : SmoothRiemannianMetric I M) (hpos : positiveRicciMetric g₀)
    (P : HamiltonFiniteTimeFlow g₀) (hD : P.D = RealTimeInterval.closedOpen 0 omega homega)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in Filter.atTop, ∀ (x : M),
      let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
      ∀ (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)), OrthonormalBasisAt g x b →
        |DifferentialGeometry.Geometry.Riemannian.sectionalCurvature g x (b 0) (b 1) -
          metricScalarAt g x / 6| < η := by
  obtain ⟨δ, C, hδ, _, _, hbound⟩ :=
    exists_uniform_record_sectional_error homega hM g₀ hpos P hD Q hsel
  have hpow : Tendsto (fun i => hamiltonBlowupScale P Q i ^ (-δ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδ).comp (hamilton_blowup_scale_tendsto_at_top homega P hD Q hsel)
  have hlim : Filter.Tendsto (fun i => C * hamiltonBlowupScale P Q i ^ (-δ))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have hsqrt : Filter.Tendsto (fun i => Real.sqrt (C * hamiltonBlowupScale P Q i ^ (-δ)))
      Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hlim.sqrt
  filter_upwards [hsqrt.eventually_lt_const hη] with i hi
  exact fun x b hb => (hbound i x b hb).trans_lt hi

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

section

/-! # Curvature on all of Hamilton's scalar-record slices

A compact pointed limit admits one comparison patch covering the whole limit.
Uniform scalar convergence on that patch and surjectivity of the late comparison
maps control scalar curvature back on the original manifold. Every subsequence
of records again has a round sublimit with the same marked normalization.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- When the limit slice is compact, scalar curvature converges uniformly after comparison
on the whole manifold at each fixed time of a closed convergence window. -/
theorem TerminalTimeLimit.tendstoUniformly_source_scalar [I.Boundaryless]
    {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit X a ha)
    (hcompact : CompactSpace L.limit.M) {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    TendstoUniformly
      (fun i x => (X.term (L.subseq (L.pullbacks.subseq i))).S.scalar t (L.comparisonMaps.map i x))
      (metricScalarAt (L.metric t)) atTop := by
  let : CompactSpace L.limit.M := hcompact
  obtain ⟨k, hk⟩ := L.compact_subset_patch univ isCompact_univ
  have hfull : (L.pullbacks.patch k : Set L.limit.M) = univ := eq_univ_of_univ_subset hk
  let : CompactSpace (L.pullbacks.patch k) :=
    isCompact_iff_compactSpace.mp (hfull ▸ isCompact_univ)
  have hconv : MetricCPConvergenceOn univ 2 (fun i => (L.pullbacks.pullback k i).base.metric t)
      ((L.metric t).restrictOpen (L.pullbacks.patch k))
      (L.limit.metric.restrictOpen (L.pullbacks.patch k)) := by
    intro ε hε
    obtain ⟨j, hj⟩ := L.pullbacks.convergence k univ isCompact_univ 2 ε hε
    exact ⟨j, fun i hi => hj i hi t ht⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hconv.tendstoUniformlyOn_metricScalarAt isCompact_univ) ε hε)
  refine eventually_atTop.mpr ⟨j + L.pullbacks.offset k, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + L.pullbacks.offset k :=
    ⟨n - L.pullbacks.offset k, by omega⟩
  intro x
  let z : L.pullbacks.patch k := ⟨x, hk (mem_univ x)⟩
  have h := hj i (by omega) z (mem_univ z)
  simp only [L.patch_scalar_eq, metricScalarAt_restrictOpen] at h
  exact h

namespace HamiltonPositiveRicci

variable [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)

include hT hM hpos hD in
/-- The marked scalar normalization spreads uniformly to all points on all sufficiently
late record slices. The statement concerns the actual rescalings before passage to a limit. -/
theorem hamilton_records_tendstoUniformly_scalar_one :
    TendstoUniformly (fun i => (hamiltonRescaledSolution P Q hsel i).scalar 0)
      (fun _ : M => (1 : ℝ)) atTop := by
  let : I.Boundaryless := hM.2.2.1
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  by_contra hbad
  obtain ⟨f, hf, hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  let Qf := Q.reindex f
  have hrecord := hamiltonBlowupPointSelection_reindex P Q hsel hf.tendsto_atTop
  obtain ⟨N, hN, hex⟩ := recordFlowSeq_compactness hT hM hpos P hD Qf hrecord 1 zero_lt_one
  obtain ⟨L⟩ := hex (1 / 2) (by norm_num) (by norm_num)
  have hc := recordLimit_compactSpace hT hM hpos P hD Qf hrecord 1 zero_lt_one N hN L
  obtain ⟨hr, _⟩ := recordLimit_scalar_and_sectional hT hM hpos P hD Qf hrecord
    1 zero_lt_one N hN L
  obtain ⟨j, hglobal⟩ := L.eventually_global_comparison hc (fun _ => hM.2.1)
  have htime : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) 0 := by constructor <;> norm_num
  have he := Metric.tendstoUniformly_iff.mp (L.tendstoUniformly_source_scalar hc htime) ε hε
  obtain ⟨i, hi, hnear⟩ := ((eventually_ge_atTop j).and he).exists
  obtain ⟨_, _, Φ, hmap, _⟩ := hglobal i hi
  apply hfail (N + L.subseq (L.pullbacks.subseq i))
  intro y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  have hx := hnear x
  simp only [hr, ← hmap] at hx
  exact hx

include hT hM hpos hD in
/-- Given an error, the same record threshold works at every point of the original
manifold and for every independent pair spanning a tangent two-plane there. -/
theorem hamilton_records_eventually_sectional_close_to_one_sixth {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      |sectionalCurvature ((hamiltonRescaledSolution P Q hsel i).base.metric 0) x v w - 1 / 6| <
        ε := by
  let : I.Boundaryless := hM.2.2.1
  have hplane := eventually_record_sectional_error_lt hT hM g₀ hpos P hD Q hsel (half_pos hε)
  have hscalar := Metric.tendstoUniformly_iff.mp
    (hamilton_records_tendstoUniformly_scalar_one hT hM hpos P hD Q hsel) (3 * ε) (by positivity)
  filter_upwards [hplane, hscalar] with i hi hnear
  intro x v w hvw
  let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
  obtain ⟨u, z, hu, hz, huz, hquot⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := DimensionThree.exists_orthonormal_three_frame_of_pair g x hM.2.2.2
    u z hu hz huz
  have hsec : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u z hu hz huz,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hquot.symm
  have hone : |1 - metricScalarAt g x| < 3 * ε := hnear x
  have hp := hi x b hb
  change |sectionalCurvature g x v w - 1 / 6| < ε
  rw [hsec]
  rw [abs_lt] at hp hone ⊢
  constructor <;> linarith only [hp.1, hp.2, hone.1, hone.2]

end HamiltonPositiveRicci
end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # The largest scalar curvature reached before an observation time

For a closed three-manifold with positive initial Ricci curvature, Hamilton's
compactness proof controls the whole slice at every sufficiently high scalar
record. At a later observation time the largest scalar encountered in the
past is attained. This maximum tends to infinity as the singular time is
approached from the left.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open Set Filter DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Analysis.Parabolic
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g₀ : SmoothRiemannianMetric I M} (P : HamiltonFiniteTimeFlow (I := I) g₀)

/-- The scalar-curvature record through time `t`, measured on the entire spacetime slab. -/
def scalarHistoryMaximum (t : ℝ) : ℝ :=
  sSup ((fun p : ℝ × M => P.S.scalar p.1 p.2) '' spacetimeSlab (M := M) t)

/-- A point and time realize a scalar record if no earlier value exceeds theirs. -/
def IsScalarRecordAt (t : ℝ) (x : M) : Prop :=
  ∀ s ∈ Icc 0 t, ∀ y : M, P.S.scalar s y ≤ P.S.scalar t x

variable {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hD in
/-- Choose an actual spacetime point attaining the running maximum. It is a record
at its own time, and its value bounds every point through the observation time. -/
theorem exists_scalarHistoryMaximum {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ s ∈ Icc 0 t, ∃ x : M, P.S.scalar s x = scalarHistoryMaximum P t ∧
      IsScalarRecordAt P s x ∧
      ∀ a ∈ Icc 0 t, ∀ y : M, P.S.scalar a y ≤ scalarHistoryMaximum P t := by
  let : Nonempty M := hM.2.1.toNonempty
  have hnonempty : (spacetimeSlab (M := M) t).Nonempty :=
    ⟨(0, Classical.arbitrary M), ⟨⟨le_rfl, ht.1⟩, trivial⟩⟩
  have hcompact : IsCompact (spacetimeSlab (M := M) t) :=
    isCompact_Icc.prod hM.1.isCompact_univ
  have hcont := hamilton_scalar_slab_continuous_on hT P hD t ht.2
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hnonempty hcont
  have hmaxAt (q : ℝ × M) (hq : q ∈ spacetimeSlab (M := M) t) :
      P.S.scalar q.1 q.2 ≤ P.S.scalar p.1 p.2 := isMaxOn_iff.mp hmax q hq
  have hgreat : IsGreatest ((fun q : ℝ × M => P.S.scalar q.1 q.2) '' spacetimeSlab (M := M) t)
      (P.S.scalar p.1 p.2) :=
    ⟨⟨p, hp, rfl⟩, fun _ ⟨q, hq, hval⟩ => hval ▸ hmaxAt q hq⟩
  have heq := hgreat.csSup_eq
  refine ⟨p.1, hp.1, p.2, heq.symm, ?_, ?_⟩
  · intro a ha y
    exact hmaxAt (a, y) ⟨⟨ha.1, ha.2.trans hp.1.2⟩, trivial⟩
  · intro a ha y
    exact (hmaxAt (a, y) ⟨ha, trivial⟩).trans_eq heq.symm

variable [CompleteSpace E] [SigmaCompactSpace M] (hpos : positiveRicciMetric g₀)

omit [CompleteSpace E] in
include hM hpos hD in
/-- As the singular time is approached, the largest scalar curvature yet observed
tends to infinity without requiring the observation times themselves to be records. -/
theorem tendsto_scalarHistoryMaximum_at_singularity :
    Tendsto (scalarHistoryMaximum P) (𝓝[<] T) atTop := by
  let : I.Boundaryless := hM.2.2.1
  have hblow := hamilton_scalar_blowup hT hM P hD (hamilton_ricci_nonnegative hT hM hpos P hD)
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨s, x, hs, hBx⟩ := hblow B
  rw [hD] at hs
  have hs' : s ∈ Ico 0 T := hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs'.2),
    self_mem_nhdsWithin (a := T) (s := Iio T)] with t hst ht
  obtain ⟨_, _, _, _, _, hbound⟩ := exists_scalarHistoryMaximum P hT hM hD
    (show t ∈ Ico 0 T from ⟨hs'.1.trans hst.le, ht⟩)
  exact hBx.le.trans (hbound s ⟨hs'.1, hst.le⟩ x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
include hD in
/-- Sequences of actual historical maximizers with growing heights and times
bounded away from zero supply all the marked rescaling hypotheses. -/
theorem pointSelection_of_scalar_records (Q : HamiltonBlowup M)
    (hrec : ∀ i, IsScalarRecordAt P (Q.time i) (Q.point i))
    (htime : ∀ i, Q.time i ∈ Ioo 0 T)
    (hscale : ∀ i, 0 < hamiltonBlowupScale P Q i)
    (hproduct : Tendsto (fun i => hamiltonBlowupScale P Q i * Q.time i) atTop atTop) :
    hamiltonBlowupPointSelection P Q := by
  refine ⟨hscale, fun i => (htime i).1, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hD]
    exact ⟨(htime i).1.le, (htime i).2⟩
  · intro B
    exact eventually_atTop.mp ((tendsto_atTop.mp hproduct) B)
  · intro i
    simp only [hamiltonRescaledScalar, hamiltonRescaledTime, zero_div, add_zero]
    exact inv_mul_cancel₀ (hscale i).ne'
  · intro i s x hleft hright
    let q := hamiltonBlowupScale P Q i
    have hq : 0 < q := hscale i
    have hlo : -(Q.time i) ≤ s / q := (le_div_iff₀ hq).mpr (by linarith only [hleft])
    have hhi : s / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hright hq.le
    have hbound := hrec i (Q.time i + s/q) ⟨by linarith, by linarith⟩ x
    change q⁻¹ * P.S.scalar (Q.time i + s/q) x ≤ 1
    rw [← div_eq_inv_mul]
    exact (div_le_one hq).mpr hbound

include hM hpos hD in
/-- One height threshold controls the scalar on every record slice, independently
of how the records were chosen. -/
theorem uniform_scalar_at_high_records {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x : M, IsScalarRecordAt P t x → B < P.S.scalar t x →
      ∀ y : M, |P.S.scalar t y / P.S.scalar t x - 1| < ε := by
  classical
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨s₀, hs₀, x₀, heq₀, _, hhalf⟩ := exists_scalarHistoryMaximum P hT hM hD
    (show T / 2 ∈ Ico 0 T from ⟨by linarith, by linarith⟩)
  let H := scalarHistoryMaximum P (T / 2)
  by_contra! hbad
  have hex (i : ℕ) := hbad (max H 0 + i + 1)
  choose t ht x hrec hhigh y hy using hex
  let Q : HamiltonBlowup M := ⟨x, t⟩
  have hq (i : ℕ) : (i : ℝ) + 1 ≤ hamiltonBlowupScale P Q i := by
    have hh := hhigh i
    change _ ≤ P.S.scalar (t i) (x i)
    linarith only [hh, le_max_right H 0]
  have htime (i : ℕ) : T / 2 < t i := by
    by_contra! h
    have hb := hhalf (t i) ⟨(ht i).1, h⟩ (x i)
    have hh := hhigh i
    change P.S.scalar (t i) (x i) ≤ H at hb
    linarith only [hb, hh, le_max_left H 0, Nat.cast_nonneg (α := ℝ) i]
  have hscale (i : ℕ) : 0 < hamiltonBlowupScale P Q i :=
    lt_of_lt_of_le (by positivity) (hq i)
  have hprod : Tendsto (fun i => hamiltonBlowupScale P Q i * Q.time i) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    obtain ⟨N, hN⟩ := exists_nat_ge (B / (T / 2))
    filter_upwards [eventually_ge_atTop N] with i hi
    have hi' : (N : ℝ) ≤ i := by exact_mod_cast hi
    calc
      B ≤ (N : ℝ) * (T / 2) := (div_le_iff₀ (half_pos hT)).mp hN
      _ ≤ hamiltonBlowupScale P Q i * Q.time i :=
        mul_le_mul (by linarith only [hi', hq i]) (htime i).le (half_pos hT).le (hscale i).le
  have hsel := pointSelection_of_scalar_records P hT hD Q hrec
    (fun i => ⟨(half_pos hT).trans (htime i), (ht i).2⟩) hscale hprod
  have hconv := Metric.tendstoUniformly_iff.mp
    (hamilton_records_tendstoUniformly_scalar_one hT hM hpos P hD Q hsel) ε hε
  obtain ⟨i, hi⟩ := hconv.exists
  have hnear := hi (y i)
  simp only [hamiltonRescaledSolution, parabolicSolution_scalar, parabolicTime, zero_div, add_zero,
    Real.dist_eq] at hnear
  apply (hy i).not_gt
  simpa only [Q, hamiltonBlowupScale, hamiltonScalar, hamiltonSolution, div_eq_inv_mul,
    abs_sub_comm] using hnear

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Sharp pointwise estimate for the curvature of a plane in dimension three

Resolve the squared norm of trace-free Ricci into the error on the chosen plane
and four squared components. Its normal is the third vector in an arbitrary
orthonormal three-frame. The formula also identifies the equality case.
-/

open Bundle
open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The squared error left in the sharp plane estimate, in an adapted frame.
The scalar parts cancel from the difference of tangential diagonal entries
and vanish in the off-diagonal entries. -/
theorem sectionalDefect_sum_of_squares
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    2 * normSq0S g x 2 (metricRicciAt g x -
        (metricScalarAt g x / 3) • metricTensorField g x) -
      3 * (sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6) ^ 2 =
      (ricciTensor g x (b 0) (b 0) - ricciTensor g x (b 1) (b 1)) ^ 2 +
        4 * ((ricciTensor g x (b 0) (b 1)) ^ 2 + (ricciTensor g x (b 0) (b 2)) ^ 2 +
          (ricciTensor g x (b 1) (b 2)) ^ 2) := by
  classical
  let S := metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x
  have hnorm : normSq0S g x 2 S = ∑ i, ∑ j, (S (vec2 (b i) (b j))) ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq g x 2 b (metricInverseInBasis_of_orthonormal g b hb),
      sum_fin_two_fun]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [component0S_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hentry (i j : Fin 3) : S (vec2 (b i) (b j)) =
      ricciTensor g x (b i) (b j) - (metricScalarAt g x / 3) * (if i = j then 1 else 0) := by
    change metricRicciAt g x (vec2 (b i) (b j)) -
      (metricScalarAt g x / 3) * metricTensorField g x (vec2 (b i) (b j)) = _
    rw [metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply]
    change _ - _ * g.inner x (b i) (b j) = _
    rw [hb i j]
    rfl
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  change 2 * normSq0S g x 2 S - _ = _
  rw [hnorm, sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  simp only [Fin.sum_univ_three, hentry]
  norm_num
  rw [ricciTensor_symm g x (b 1) (b 0), ricciTensor_symm g x (b 2) (b 0),
    ricciTensor_symm g x (b 2) (b 1), htrace]
  ring

/-- The deviation of one plane from one sixth of the scalar curvature uses
at most two thirds of the squared norm of trace-free Ricci. -/
theorem sectionalDefect_sq_le_two_thirds
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    (sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6) ^ 2 ≤
      2 / 3 * normSq0S g x 2
        (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) := by
  have hid := sectionalDefect_sum_of_squares g x b hb
  have hnonneg : 0 ≤ (ricciTensor g x (b 0) (b 0) - ricciTensor g x (b 1) (b 1)) ^ 2 +
      4 * ((ricciTensor g x (b 0) (b 1)) ^ 2 + (ricciTensor g x (b 0) (b 2)) ^ 2 +
        (ricciTensor g x (b 1) (b 2)) ^ 2) := by positivity
  linarith only [hid, hnonneg]

/-- Equality occurs precisely when the unit normal is an eigenvector and Ricci
restricts to a scalar form on the chosen plane. -/
theorem sectionalDefect_sq_eq_two_thirds_iff
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    (sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6) ^ 2 =
        2 / 3 * normSq0S g x 2
          (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) ↔
      ricciTensor g x (b 0) (b 0) = ricciTensor g x (b 1) (b 1) ∧
      ricciTensor g x (b 0) (b 1) = 0 ∧ ricciTensor g x (b 0) (b 2) = 0 ∧
      ricciTensor g x (b 1) (b 2) = 0 := by
  have hid := sectionalDefect_sum_of_squares g x b hb
  constructor
  · intro h
    have hz : (ricciTensor g x (b 0) (b 0) - ricciTensor g x (b 1) (b 1)) ^ 2 +
        4 * ((ricciTensor g x (b 0) (b 1)) ^ 2 + (ricciTensor g x (b 0) (b 2)) ^ 2 +
          (ricciTensor g x (b 1) (b 2)) ^ 2) = 0 := by linarith only [hid, h]
    rcases (add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).mp hz with ⟨ha, hmix⟩
    have hz' := (mul_eq_zero.mp hmix).resolve_left (by norm_num)
    rcases (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp hz' with ⟨hab, hc⟩
    rcases (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hab with ⟨hd, he⟩
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha), sq_eq_zero_iff.mp hd,
      sq_eq_zero_iff.mp he, sq_eq_zero_iff.mp hc⟩
  · rintro ⟨ha, hd, he, hc⟩
    rw [ha, hd, he, hc] at hid
    linarith only [hid]

/-- The sharp estimate for a plane presented by any independent spanning pair. -/
theorem sectionalDefect_sq_le_two_thirds_of_independent
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    (sectionalCurvature g x v w - metricScalarAt g x / 6) ^ 2 ≤
      2 / 3 * normSq0S g x 2
        (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) := by
  obtain ⟨u, z, hu, hz, huz, hcurv⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := exists_orthonormal_three_frame_of_pair g x hdim u z hu hz huz
  have hplane : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u z hu hz huz,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hcurv.symm
  rw [hplane]
  exact sectionalDefect_sq_le_two_thirds g x b hb

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end

section

/-! # Spatial extrema of scalar curvature on a compact Ricci flow

On any regular closed time interval, scalar curvature retains every initial lower
bound. On a positive-scalar flow the reciprocal has affine barriers at its
spatial extrema. The argument takes a maximum on a compact cylinder, so it
requires no differentiable choice of a moving extremum.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

/-- At a maximum of the tilted function in space-time, the left time derivative
is nonnegative. Strictly tilting down in time excludes a new maximum. -/
private theorem max_bound_of_spatial_max_deriv {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b B : ℝ} (hab : a ≤ b) (u : ℝ → X → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioc a b, ∀ x : X, (∀ y : X, u t y ≤ u t x) →
      ∃ v ≤ 0, HasDerivAt (fun q => u q x) v t)
    (hinit : ∀ x : X, u a x ≤ B) : ∀ x : X, u b x ≤ B := by
  intro y
  rcases hab.eq_or_lt with rfl | hab
  · exact hinit y
  by_contra! hbad
  let e := (u b y - B) / (2 * (b - a))
  have hd : 0 < 2 * (b - a) := by linarith
  have he : 0 < e := div_pos (sub_pos.mpr hbad) hd
  have htilt : e * (2 * (b - a)) = u b y - B := div_mul_cancel₀ _ hd.ne'
  let F (p : ℝ × X) := u p.1 p.2 - e * (p.1 - a)
  have hc : ContinuousOn F (Icc a b ×ˢ univ) :=
    hcont.sub (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  obtain ⟨⟨q, x⟩, hmem, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    (show (Icc a b ×ˢ (univ : Set X)).Nonempty from ⟨(b,y), ⟨hab.le, le_rfl⟩, trivial⟩) hc
  have htest : F (b, y) ≤ F (q, x) := hmax ⟨⟨hab.le, le_rfl⟩, trivial⟩
  have ha : a < q := by
    by_contra! h
    have hqa := le_antisymm h hmem.1.1
    subst q
    dsimp only [F] at htest
    nlinarith only [htest, htilt, hinit x, hbad]
  have hx (z : X) : u q z ≤ u q x :=
    (sub_le_sub_iff_right (e * (q - a))).mp (hmax (show (q,z) ∈ Icc a b ×ˢ univ from
      ⟨hmem.1, trivial⟩))
  obtain ⟨v, hv, h⟩ := hderiv q ⟨ha, hmem.1.2⟩ x hx
  let ψ (z : ℝ) := F (z + a, x)
  have htop : IsMaxOn ψ (Icc 0 (b-a)) (q-a) := by
    intro z hz
    change F (z+a,x) ≤ F (q-a+a,x)
    rw [sub_add_cancel]
    exact hmax ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, trivial⟩
  have hq' : q-a ∈ Icc 0 (b-a) := ⟨by linarith, by linarith [hmem.1.2]⟩
  have hnonneg := derivWithin_nonneg_at_Icc_max_of_pos htop.isLocalMaxOn hq' (sub_pos.mpr ha)
  have hder : HasDerivAt ψ (v-e) (q-a) := by
    have hφ := h.sub (((hasDerivAt_id q).sub_const a).const_mul e)
    have hadd := (hasDerivAt_id (q-a)).add_const a
    have hφ' := (show HasDerivAt (fun t => u t x - e * (t-a)) (v-e) (q-a+a) by
      simpa [Pi.sub_def, id_eq] using hφ)
    simpa [ψ, F, Function.comp_def, id_eq] using hφ'.comp (q-a) hadd
  have hval := hder.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith) _ hq')
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)

omit [CompactSpace M] in
private theorem scalar_laplacian_nonneg_at_min (t : ℝ) {x : M}
    (hmin : ∀ y, S.scalar t x ≤ S.scalar t y) :
    0 ≤ laplacianAt (flowG S) t (S.scalar t) x := by
  have hf := scalarSmoothOfSolution (I := I) S t
  apply laplacian_nonnegative_at_spatial_min_family (I := I) (flowG S) t
  · exact Filter.Eventually.of_forall hmin
  · exact hf.mdifferentiable (by simp) x
  · exact Filter.Eventually.of_forall (hf.mdifferentiable (by simp))
  · exact gradientFun_mdiffAt (I := I) ((flowG S).metric t) hf x

include hS in
/-- A scalar floor on one regular slice persists on every later slice of the
chosen compact regular time interval. The floor may be any real number. -/
theorem SolutionOn.scalar_lower_bound_persists {s t c : ℝ} (hst : s ≤ t)
    (hslab : Icc s t ⊆ D.regular) (hinit : ∀ x, c ≤ S.scalar s x) :
    ∀ x, c ≤ S.scalar t x := by
  have hc := hS.scalarCont.mono (Set.prod_mono
    (fun q hq => D.regular_subset (hslab hq)) (Set.Subset.rfl (s := (univ : Set M))))
  have hb := max_bound_of_spatial_max_deriv (B := -c) hst (fun q x => -S.scalar q x) hc.neg
    (by
      intro q hq x hx
      have hr := hslab ⟨hq.1.le, hq.2⟩
      have hd := (scalarEvolution_of_isSolution S hS (flowG S) (fun _ => rfl) (fun _ => rfl)
        ⟨q, hr⟩ x).hasDerivAt (D.regular_mem_nhds hr)
      have hl := scalar_laplacian_nonneg_at_min S q (fun y => neg_le_neg_iff.mp (hx y))
      refine ⟨_, ?_, hd.neg⟩
      exact neg_nonpos.mpr (add_nonneg hl (mul_nonneg zero_le_two (normSq0S_nonneg ..))))
    (fun y => neg_le_neg (hinit y))
  exact fun x => neg_le_neg_iff.mp (hb x)
-- End of SolutionOn.scalar_lower_bound_persists

include hS in
/-- Compare the reciprocal scalar with two affine functions, starting on any regular
slice. The hypotheses bound the reaction term, with no assumption on the Laplacian. -/
theorem SolutionOn.reciprocal_scalar_bounds {s t m U α β : ℝ} (hst : s ≤ t)
    (hslab : Icc s t ⊆ D.regular) (hm : 0 < m) (hU : 0 < U)
    (hinit : ∀ x : M, m ≤ S.scalar s x ∧ S.scalar s x ≤ U)
    (hreact : ∀ q ∈ Icc s t, ∀ x : M, α * S.scalar q x ^ 2 ≤ 2 * ricciNorm S q x ∧
      2 * ricciNorm S q x ≤ β * S.scalar q x ^ 2) :
    ∀ x : M, U⁻¹ - β * (t-s) ≤ (S.scalar t x)⁻¹ ∧
      (S.scalar t x)⁻¹ ≤ m⁻¹ - α * (t-s) := by
  have hpos (q : ℝ) (hq : q ∈ Icc s t) (z : M) : 0 < S.scalar q z :=
    hm.trans_le (S.scalar_lower_bound_persists hS hq.1
      (fun _ h => hslab ⟨h.1, h.2.trans hq.2⟩) (fun y => (hinit y).1) z)
  have hc : ContinuousOn (fun p : ℝ × M => (S.scalar p.1 p.2)⁻¹) (Icc s t ×ˢ univ) :=
    (hS.scalarCont.mono (Set.prod_mono (fun _ h => D.regular_subset (hslab h))
      (Set.Subset.rfl (s := (univ : Set M))))).inv₀ (fun p hp => (hpos p.1 hp.1 p.2).ne')
  let L (q : ℝ) (z : M) := laplacianAt (flowG S) q (S.scalar q) z
  have hd (q : ℝ) (hq : q ∈ Icc s t) (z : M) : HasDerivAt (fun τ => (S.scalar τ z)⁻¹)
      (-(L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2) q := by
    have h := scalarEvolution_of_isSolution S hS (flowG S) (fun _ => rfl) (fun _ => rfl)
      ⟨q, hslab hq⟩ z
    exact (h.hasDerivAt (D.regular_mem_nhds (hslab hq))).inv (hpos q hq z).ne'
  have low := max_bound_of_spatial_max_deriv (B := -U⁻¹ - β*s) hst
    (fun q z => -(S.scalar q z)⁻¹ - β*q)
    (hc.neg.sub (continuous_const.mul continuous_fst).continuousOn)
    (by
      intro q hq z hz
      have hq' : q ∈ Icc s t := ⟨hq.1.le, hq.2⟩
      have hmax (y : M) : S.scalar q y ≤ S.scalar q z :=
        (inv_le_inv₀ (hpos q hq' z) (hpos q hq' y)).mp
          (neg_le_neg_iff.mp ((sub_le_sub_iff_right _).mp (hz y)))
      have hL : L q z ≤ 0 := laplacianAt_nonpos_at_spatial_max (flowG S) q
        (Filter.Eventually.of_forall hmax) (scalarSmoothOfSolution S q)
      have hr := (hreact q hq' z).2
      refine ⟨-(-(L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2) - β, ?_, ?_⟩
      · rw [neg_div, neg_neg, sub_nonpos, div_le_iff₀ (sq_pos_of_pos (hpos q hq' z))]
        linarith
      · simpa [Pi.sub_def, Pi.neg_def, id_eq] using
          (hd q hq' z).neg.sub ((hasDerivAt_id q).const_mul β))
    (fun z => sub_le_sub_right
      (neg_le_neg ((inv_le_inv₀ hU (hpos s ⟨le_rfl, hst⟩ z)).mpr (hinit z).2)) _)
  have high := max_bound_of_spatial_max_deriv (B := m⁻¹ + α*s) hst
    (fun q z => (S.scalar q z)⁻¹ + α*q) (hc.add (continuous_const.mul continuous_fst).continuousOn)
    (by
      intro q hq z hz
      have hq' : q ∈ Icc s t := ⟨hq.1.le, hq.2⟩
      have hmin (y : M) : S.scalar q z ≤ S.scalar q y :=
        (inv_le_inv₀ (hpos q hq' y) (hpos q hq' z)).mp
          ((add_le_add_iff_right _).mp (hz y))
      have hL : 0 ≤ L q z := scalar_laplacian_nonneg_at_min S q hmin
      have hr := (hreact q hq' z).1
      refine ⟨-(L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2 + α, ?_, ?_⟩
      · rw [neg_div]
        have : α ≤ (L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos (hpos q hq' z))).mpr (by linarith)
        linarith
      · simpa [Pi.add_def, id_eq] using (hd q hq' z).add ((hasDerivAt_id q).const_mul α))
    (fun z => add_le_add_left ((inv_le_inv₀ (hpos s ⟨le_rfl, hst⟩ z) hm).mpr (hinit z).1) _)
  intro x
  constructor <;> linarith only [low x, high x]
-- End of SolutionOn.reciprocal_scalar_bounds

namespace HamiltonPositiveRicci

open DifferentialGeometry.Topology.ThreeManifold

variable {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

omit [I.Boundaryless] [CompactSpace M] in
include hT hM hpos hD in
/-- The two scalar reciprocal barriers constrain the remaining time to a finite
Hamilton singularity. The factor two in the pinching hypothesis is the factor
in the scalar evolution equation. -/
theorem hamilton_remaining_time_of_relative_pinching {s m U η : ℝ} (hs : s ∈ Ioo 0 T)
    (hm : 0 < m) (hU : 0 < U) (hη : 0 ≤ η)
    (hinit : ∀ x : M, m ≤ P.S.scalar s x ∧ P.S.scalar s x ≤ U)
    (hpin : ∀ q ∈ Ico s T, ∀ x : M,
      2 * traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) q x ≤ η * P.S.scalar q x ^ 2) :
    (T-s)*m ≤ 3/2 ∧ 1/(2/3+η) ≤ (T-s)*U := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let β : ℝ := 2/3 + η
  have hβ : 0 < β := by dsimp [β]; linarith
  have hR := hamilton_scalar_positive hT hM g₀ hpos P hD
  have hbounds (q : ℝ) (hq : q ∈ Ico s T) (x : M) :
      U⁻¹ - β*(q-s) ≤ (P.S.scalar q x)⁻¹ ∧
        (P.S.scalar q x)⁻¹ ≤ m⁻¹ - (2/3)*(q-s) := by
    apply P.S.reciprocal_scalar_bounds P.isSmooth.isSolution hq.1 _ hm hU hinit _ x
    · intro u hu
      rw [hD]
      exact ⟨hs.1.trans_le hu.1, hu.2.trans_lt hq.2⟩
    · intro u hu y
      have ht := hamilton_scalar_sq_le_three_ricci_norm_sq hM.2.2.2 P u y
      change 1/3 * P.S.scalar u y ^ 2 ≤ ricciNorm P.S u y at ht
      have hp := hpin u ⟨hu.1, hu.2.trans_lt hq.2⟩ y
      change 2 * (ricciNorm P.S u y - P.S.scalar u y ^ 2 / 3) ≤ η * P.S.scalar u y ^ 2 at hp
      dsimp only [β]
      constructor <;> nlinarith only [ht, hp]
  constructor
  · by_contra! hlate
    let q : ℝ := s + (3/2)/m
    have hq : q ∈ Ico s T := by
      refine ⟨le_add_of_nonneg_right (div_nonneg (by norm_num) hm.le), ?_⟩
      have hlt := (div_lt_iff₀ hm).mpr hlate
      dsimp [q]
      linarith
    let y : M := Classical.choice inferInstance
    have hcar : q ∈ P.D.carrier := hD ▸ ⟨hs.1.le.trans hq.1, hq.2⟩
    have hzero : m⁻¹ - (2/3)*(q-s) = 0 := by
      dsimp only [q]
      field_simp
      ring
    have hp := inv_pos.mpr (hR q hcar y)
    linarith only [hp, (hbounds q hq y).2, hzero]
  · change 1/β ≤ (T-s)*U
    by_contra! hshort
    let d := U⁻¹ - β*(T-s)
    have hd : 0 < d := by
      have hmul := (lt_div_iff₀ hβ).mp hshort
      change 0 < U⁻¹ - β*(T-s)
      rw [inv_eq_one_div, sub_pos, lt_div_iff₀ hU]
      linarith only [show β*(T-s)*U = (T-s)*U*β by ring, hmul]
    have hpre : Icc 0 s ⊆ P.D.carrier := by
      intro q hq
      rw [hD]
      exact ⟨hq.1, hq.2.trans_lt hs.2⟩
    have hc := P.isSmooth.isSolution.scalarCont.mono
      (Set.prod_mono hpre (Set.Subset.rfl (s := (univ : Set M))))
    obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hc).bddAbove
    have hblow := hamilton_scalar_blowup hT hM P hD (hamilton_ricci_nonnegative hT hM hpos P hD)
    obtain ⟨q, x, hcar, hlarge⟩ := hblow (max B d⁻¹)
    change max B d⁻¹ < P.S.scalar q x at hlarge
    have hq : q ∈ Ico 0 T := by rwa [hD] at hcar
    by_cases hearly : q ≤ s
    · exact (not_lt_of_ge (hB ⟨(q,x), ⟨⟨hq.1, hearly⟩, trivial⟩, rfl⟩))
        ((le_max_left _ _).trans_lt hlarge)
    · have hfloor : d ≤ (P.S.scalar q x)⁻¹ := by
        have ht := mul_le_mul_of_nonneg_left (sub_le_sub_right hq.2.le s) hβ.le
        exact (sub_le_sub_left ht U⁻¹).trans (hbounds q ⟨le_of_not_ge hearly, hq.2⟩ x).1
      have hub : P.S.scalar q x ≤ d⁻¹ := by
        simpa using (inv_le_inv₀ (inv_pos.mpr (hR q hcar x)) hd).mpr hfloor
      exact (not_lt_of_ge hub) ((le_max_right _ _).trans_lt hlarge)
-- End of hamilton_remaining_time_of_relative_pinching

omit [I.Boundaryless] [CompactSpace M] in
include hT hM hpos hD in
/-- Given any positive tolerance, a sufficiently large scalar floor on the starting
slice alone gives both sharp remaining-time bounds. Hamilton's pinching and the
persistence of that floor supply the reaction bound on the entire remaining flow. -/
theorem hamilton_remaining_time_of_large_scalar_floor {η : ℝ} (hη : 0 < η) :
    ∃ H > 0, ∀ s ∈ Ioo 0 T, ∀ m U : ℝ, H ≤ m →
      (∀ x : M, m ≤ P.S.scalar s x ∧ P.S.scalar s x ≤ U) →
      (T-s)*m ≤ 3/2 ∧ 1/(2/3+η) ≤ (T-s)*U := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; norm_num⟩
  obtain ⟨δ, C, hδ, _, _, hratio⟩ := hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  have hlim : Tendsto (fun a : ℝ => C * a ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop hδ)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hη))
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro s hs m U hH hi
  have hm : 0 < m := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hH
  let z : M := Classical.choice inferInstance
  have hU : 0 < U := hm.trans_le ((hi z).1.trans (hi z).2)
  apply hamilton_remaining_time_of_relative_pinching hT hM hpos P hD hs hm hU hη.le hi
  intro q hq x
  have hr (v) (hv : v ∈ Icc s q) : v ∈ P.D.regular := by
    rw [hD]
    exact ⟨hs.1.trans_le hv.1, hv.2.trans_lt hq.2⟩
  have hR := P.S.scalar_lower_bound_persists P.isSmooth.isSolution hq.1 hr (fun y => (hi y).1) x
  have hsmall := hB (P.S.scalar q x) (((le_max_right _ _).trans hH).trans hR)
  have hpin := hratio q (P.D.regular_subset (hr q ⟨hq.1, le_rfl⟩)) x
  have hsq := sq_pos_of_pos (hm.trans_le hR)
  have he := (div_le_iff₀ hsq).mp hpin
  have hs' := mul_le_mul_of_nonneg_right hsmall.le hsq.le
  change traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) q x ≤
    C * P.S.scalar q x ^ (-δ) * P.S.scalar q x ^ 2 at he
  linarith only [he, hs']
-- End of hamilton_remaining_time_of_large_scalar_floor

end HamiltonPositiveRicci

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Scalar curvature at arbitrary times before Hamilton's singular time

The last scalar record before an observation time carries an almost constant
scalar lower bound. The scalar maximum principle preserves that bound through
the observation time. The history maximum itself bounds the scalar from above.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open Set Filter DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hpos hD in
/-- Passing the lower bound from the record to an arbitrary observation time. -/
private theorem uniform_scalar_of_high_records_of_lower_bound
    (hpersist : ∀ s t : ℝ, 0 < s → s ≤ t → t < T → ∀ c : ℝ,
      (∀ y : M, c ≤ P.S.scalar s y) → ∀ y : M, c ≤ P.S.scalar t y) :
    TendstoUniformly (fun t y => P.S.scalar t y / scalarHistoryMaximum P t)
      (fun _ : M => (1 : ℝ)) (𝓝[<] T) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨B, hrecords⟩ := uniform_scalar_at_high_records P hT hM hD hpos (half_pos hε)
  let H₀ := scalarHistoryMaximum P 0
  obtain ⟨_, _, _, _, _, hinitial⟩ := exists_scalarHistoryMaximum P hT hM hD
    (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl, hT⟩)
  have hhigh := (tendsto_atTop.mp (tendsto_scalarHistoryMaximum_at_singularity P hT hM hD hpos))
    (max (max B H₀) 0 + 1)
  filter_upwards [hhigh, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
    self_mem_nhdsWithin (a := T) (s := Iio T)] with t hheight ht₀ htT
  let H := scalarHistoryMaximum P t
  change max (max B H₀) 0 + 1 ≤ H at hheight
  have hH : 0 < H := by linarith only [hheight, le_max_right (max B H₀) 0]
  obtain ⟨s, hs, p, heq, hrecord, hupper⟩ := exists_scalarHistoryMaximum P hT hM hD
    (show t ∈ Ico 0 T from ⟨ht₀.le, htT⟩)
  change P.S.scalar s p = H at heq
  have hs₀ : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    have hb := hinitial 0 ⟨le_rfl, le_rfl⟩ p
    change P.S.scalar 0 p ≤ H₀ at hb
    rw [← h] at heq
    linarith only [hheight, le_max_left (max B H₀) 0, le_max_right B H₀, heq, hb]
  have hB : B < P.S.scalar s p := by
    linarith only [hheight, le_max_left (max B H₀) 0, le_max_left B H₀, heq]
  have hlow (y : M) : (1 - ε / 2) * H ≤ P.S.scalar s y := by
    have hclose := hrecords s ⟨hs.1, hs.2.trans_lt htT⟩ p hrecord hB y
    rw [heq, abs_lt] at hclose
    exact ((lt_div_iff₀ hH).mp (by linarith only [hclose.1])).le
  intro y
  have hmin := hpersist s t hs₀ hs.2 htT ((1 - ε / 2) * H) hlow y
  have hmax := hupper t ⟨ht₀.le, le_rfl⟩ y
  change P.S.scalar t y ≤ H at hmax
  have hnear := (le_div_iff₀ hH).mpr hmin
  have hone := (div_le_one hH).mpr hmax
  rw [Real.dist_eq, abs_lt]
  change -ε < 1 - P.S.scalar t y / H ∧ 1 - P.S.scalar t y / H < ε
  constructor <;> linarith only [hnear, hone, hε]

include hM hpos hD in
/-- On the original manifold, at every sufficiently late time, every scalar
curvature divided by the running maximum is uniformly close to one. -/
theorem tendstoUniformly_scalar_div_historyMaximum :
    TendstoUniformly (fun t y => P.S.scalar t y / scalarHistoryMaximum P t)
      (fun _ : M => (1 : ℝ)) (𝓝[<] T) := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  apply uniform_scalar_of_high_records_of_lower_bound P hT hM hpos hD
  intro s t hs hst ht c hinit
  apply P.S.scalar_lower_bound_persists P.isSmooth.toIsSolutionOn hst _ hinit
  intro a ha
  rw [hD]
  exact ⟨hs.trans_le ha.1, ha.2.trans_lt ht⟩

include hM hpos hD in
/-- Scalar curvature tends uniformly to infinity in the original units. -/
theorem eventually_scalar_above_at_singularity (B : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∀ x : M, B < P.S.scalar t x := by
  have hconv := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_scalar_div_historyMaximum P hT hM hpos hD) (1 / 2) (by norm_num)
  have hhigh := tendsto_atTop.mp
    (tendsto_scalarHistoryMaximum_at_singularity P hT hM hD hpos) (2 * max B 0 + 1)
  filter_upwards [hconv, hhigh] with t ht hH x
  have hposH : 0 < scalarHistoryMaximum P t := by linarith only [hH, le_max_right B 0]
  have hnear := ht x
  rw [Real.dist_eq, abs_lt] at hnear
  have hratio : (1 / 2 : ℝ) < P.S.scalar t x / scalarHistoryMaximum P t := by
    linarith only [hnear.2]
  have hmin := (lt_div_iff₀ hposH).mp hratio
  linarith only [hmin, hH, le_max_left B 0]

include hM hpos hD in
/-- The sharp scalar extinction scale at every point and every late time.
Its only flow inputs are the smooth finite singular flow starting at a metric
with positive Ricci curvature on a closed connected three-manifold. -/
theorem tendstoUniformly_remainingTime_mul_scalar :
    TendstoUniformly (fun t y => (T - t) * P.S.scalar t y)
      (fun _ : M => (3 / 2 : ℝ)) (𝓝[<] T) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let a := min (1 / 4 : ℝ) (ε / 8)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hquarter : a ≤ 1 / 4 := min_le_left _ _
  have hsmall : a ≤ ε / 8 := min_le_right _ _
  have hden : 0 < 1 - a := by linarith
  obtain ⟨B, hB, hbar⟩ := hamilton_remaining_time_of_large_scalar_floor hT hM hpos P hD ha
  have hconv := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_scalar_div_historyMaximum P hT hM hpos hD) a ha
  have hhigh := tendsto_atTop.mp (tendsto_scalarHistoryMaximum_at_singularity P hT hM hD hpos)
    (B / (1 - a))
  filter_upwards [hconv, hhigh, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
    self_mem_nhdsWithin (a := T) (s := Iio T)] with t ht hH ht₀ htT
  let H := scalarHistoryMaximum P t
  have hminB : B ≤ (1 - a) * H := by
    simpa only [mul_comm] using (div_le_iff₀ hden).mp hH
  have hHpos : 0 < H := (div_pos hB hden).trans_le hH
  obtain ⟨_, _, _, _, _, hupper⟩ := exists_scalarHistoryMaximum P hT hM hD
    (show t ∈ Ico 0 T from ⟨ht₀.le, htT⟩)
  have hsand (y : M) : (1 - a) * H ≤ P.S.scalar t y ∧ P.S.scalar t y ≤ H := by
    have hc := ht y
    rw [Real.dist_eq, abs_lt] at hc
    exact ⟨((lt_div_iff₀ hHpos).mp (by linarith only [hc.2])).le, hupper t ⟨ht₀.le, le_rfl⟩ y⟩
  obtain ⟨h1, h2⟩ := hbar t ⟨ht₀, htT⟩ ((1 - a) * H) H hminB hsand
  have hu : 0 ≤ T - t := sub_nonneg.mpr htT.le
  have hHi : (T - t) * H ≤ (3 / 2) / (1 - a) :=
    (le_div_iff₀ hden).mpr (by linarith only [h1])
  have hHi' : (3 / 2 : ℝ) / (1 - a) ≤ 3 / 2 + 2 * a := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hquarter)]
  have hLo' : 3 / 2 - 4 * a ≤ (1 - a) / (2 / 3 + a) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg a, ha.le]
  intro y
  have hy1 := mul_le_mul_of_nonneg_left (hsand y).1 hu
  have hy2 := mul_le_mul_of_nonneg_left (hsand y).2 hu
  have hlo := mul_le_mul_of_nonneg_left h2 hden.le
  have hbelow : (1 - a) / (2 / 3 + a) ≤ (T - t) * P.S.scalar t y := by
    rw [div_eq_mul_one_div]
    linarith only [hlo, hy1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hsmall, hLo', hbelow, hy2, hHi, hHi', hε]

include hM hpos hD in
/-- In the original units the error on every plane, relative to the local scalar,
vanishes uniformly through all sufficiently late times. -/
theorem eventually_sectional_div_scalar_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      |sectionalCurvature (P.S.base.metric t) x v w / P.S.scalar t x - 1 / 6| < ε := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, C, hδ, _, hC, hpin⟩ := hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  have hlim : Tendsto (fun z : ℝ => C * z ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_lt_const (sq_pos_of_pos hε))
  filter_upwards [eventually_scalar_above_at_singularity P hT hM hpos hD (max B 0),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin (a := T) (s := Iio T)]
      with t hhigh ht₀ htT x v w hvw
  let R := P.S.scalar t x
  let g := P.S.base.metric t
  let K := sectionalCurvature g x v w
  let q := traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x
  have hR : 0 < R := (le_max_right B 0).trans_lt (hhigh x)
  have htime : t ∈ P.D.carrier := by rw [hD]; exact ⟨ht₀.le, htT⟩
  have hp : q / R ^ 2 ≤ C * R ^ (-δ) := hpin t htime x
  have hnear := hB R ((le_max_left B 0).trans (hhigh x).le)
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := hM.2.2.2
  have hk := DimensionThree.sectionalDefect_sq_le_two_thirds_of_independent g x hdim v w hvw
  rw [DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hdim] at hk
  change (K - R / 6) ^ 2 ≤ 2 / 3 * q at hk
  have hq : 0 ≤ q := by linarith only [hk, sq_nonneg (K - R / 6)]
  have hplane : (K - R / 6) ^ 2 / R ^ 2 ≤ q / R ^ 2 := by
    exact div_le_div_of_nonneg_right (by linarith only [hk, hq]) (sq_nonneg R)
  have heq : K / R - 1 / 6 = (K - R / 6) / R := by field_simp
  change |K / R - 1 / 6| < ε
  rw [heq]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs, div_pow]
  exact (hplane.trans hp).trans_lt hnear

include hM hpos hD in
/-- In units of the remaining time the sectional curvature of every plane tends
uniformly to one quarter, even for a plane depending on the time and the point. -/
theorem eventually_remainingTime_sectional_close_to_quarter {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      |(T - t) * sectionalCurvature (P.S.base.metric t) x v w - 1 / 4| < ε := by
  let a := min ε (1 / 4 : ℝ)
  have ha : 0 < a := lt_min hε (by norm_num)
  have hscalar := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) a ha
  filter_upwards [hscalar, eventually_sectional_div_scalar_close P hT hM hpos hD
    (show 0 < ε / 4 by positivity), eventually_scalar_above_at_singularity P hT hM hpos hD 0,
    self_mem_nhdsWithin (a := T) (s := Iio T)] with t hR hK hposR ht x v w hvw
  let R := P.S.scalar t x
  let K := sectionalCurvature (P.S.base.metric t) x v w
  let u := T - t
  have hru : |u * R - 3 / 2| < a := by simpa only [Real.dist_eq, abs_sub_comm] using hR x
  have huR : 0 ≤ u * R := mul_nonneg (sub_nonneg.mpr ht.le) (hposR x).le
  have hmax : u * R ≤ 2 := by
    have h := (abs_lt.mp hru).2
    linarith only [h, min_le_right ε (1 / 4 : ℝ)]
  have h1 : |(u * R) * (K / R - 1 / 6)| ≤ 2 * (ε / 4) := by
    rw [abs_mul, abs_of_nonneg huR]
    exact mul_le_mul hmax (hK x v w hvw).le (abs_nonneg _) (by norm_num)
  have h2 : |(u * R - 3 / 2) / 6| ≤ ε / 6 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div_of_nonneg_right (hru.le.trans (min_le_left _ _)) (by norm_num)
  have heq : u * K - 1 / 4 = (u * R) * (K / R - 1 / 6) + (u * R - 3 / 2) / 6 := by
    have hne : R ≠ 0 := (hposR x).ne'
    field_simp [hne]
    ring
  change |u * K - 1 / 4| < ε
  rw [heq]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * (ε / 4) + ε / 6 := add_le_add h1 h2
    _ < ε := by linarith

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Quantitative curvature at arbitrary times before a Hamilton singularity

The scalar minimum propagates a record estimate to every point at every later
observation up to the next record. The two reciprocal barriers turn that estimate
into a rate in units of the remaining time.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open Set Filter DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

private theorem same_scale_barriers {u R H η : ℝ}
    (hu : 0 < u) (hη : 0 ≤ η) (hsmall : η ≤ 1 / 4)
    (hlo : (1 - η) * H ≤ R) (hhi : R ≤ H)
    (hm : u * ((1 - η) * H) ≤ 3 / 2) (hU : 1 / (2 / 3 + η) ≤ u * H) :
    |u * R - 3 / 2| ≤ 4 * η := by
  have hden : 0 < 1 - η := by linarith only [hsmall]
  have hupper : u * H ≤ (3 / 2) / (1 - η) := (le_div_iff₀ hden).mpr (by linarith only [hm])
  have hc1 : (3 / 2 : ℝ) / (1 - η) ≤ 3 / 2 + 2 * η := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hη (sub_nonneg.mpr hsmall)]
  have hc2 : 3 / 2 - 4 * η ≤ (1 - η) / (2 / 3 + η) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg η, hη]
  have hl : (1 - η) / (2 / 3 + η) ≤ u * R := by
    rw [div_eq_mul_one_div]
    linarith only [mul_le_mul_of_nonneg_left hU hden.le, mul_le_mul_of_nonneg_left hlo hu.le]
  rw [abs_le]
  constructor <;> linarith only [hl, hc2, hupper, hc1, mul_le_mul_of_nonneg_left hhi hu.le, hη]

private theorem relative_defect_after_floor {R H δ β : ℝ}
    (hH : 1 ≤ H) (hfloor : H / 2 ≤ R) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : β ≤ δ) :
    R ^ (-δ) ≤ 2 * H ^ (-β) := by
  have hHp : 0 < H := by linarith
  calc
    R ^ (-δ) ≤ (H / 2) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hHp) hfloor (neg_nonpos.mpr hδ.le)
    _ = 2 ^ δ * H ^ (-δ) := by
      rw [Real.div_rpow hHp.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ 2 * H ^ (-β) := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg hβ))
        (Real.rpow_nonneg hHp.le _) (by norm_num)
      simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ')

include hM hpos hD in
private theorem eventually_history_floor_of_record_rate {β A B : ℝ}
    (hrecord : ∀ s ∈ Ico 0 T, ∀ p : M, IsScalarRecordAt P s p → B ≤ P.S.scalar s p →
      ∀ y : M, |P.S.scalar s y / P.S.scalar s p - 1| ≤ A * (P.S.scalar s p) ^ (-β)) :
    ∀ᶠ t in 𝓝[<] T, ∀ y : M,
      (1 - A * (scalarHistoryMaximum P t) ^ (-β)) * scalarHistoryMaximum P t ≤ P.S.scalar t y ∧
      P.S.scalar t y ≤ scalarHistoryMaximum P t := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let H₀ := scalarHistoryMaximum P 0
  obtain ⟨_, _, _, _, _, hi⟩ := exists_scalarHistoryMaximum P hT hM hD
    (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl, hT⟩)
  have hhigh := (tendsto_atTop.mp (tendsto_scalarHistoryMaximum_at_singularity P hT hM hD hpos))
    (max B (max H₀ 1) + 1)
  filter_upwards [hhigh, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
    self_mem_nhdsWithin (a := T) (s := Iio T)] with t ht ht₀ htT
  let Ht := scalarHistoryMaximum P t
  change max B (max H₀ 1) + 1 ≤ Ht at ht
  have hH : 0 < Ht := by linarith only [ht, le_max_right B (max H₀ 1), le_max_right H₀ 1]
  obtain ⟨s, hs, p, hval, hrec, hub⟩ := exists_scalarHistoryMaximum P hT hM hD
    (show t ∈ Ico 0 T from ⟨ht₀.le, htT⟩)
  change P.S.scalar s p = Ht at hval
  have hs₀ : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    have hb := hi 0 ⟨le_rfl, le_rfl⟩ p
    change P.S.scalar 0 p ≤ H₀ at hb
    rw [← h] at hval
    linarith only [ht, le_max_right B (max H₀ 1), le_max_left H₀ 1, hb, hval]
  have hB : B ≤ P.S.scalar s p := by linarith only [ht, hval, le_max_left B (max H₀ 1)]
  have hlo (y : M) : (1 - A * Ht ^ (-β)) * Ht ≤ P.S.scalar s y := by
    have hr := hrecord s ⟨hs.1, hs.2.trans_lt htT⟩ p hrec hB y
    rw [hval, abs_le] at hr
    exact (le_div_iff₀ hH).mp (by linarith only [hr.1])
  have hreg (q : ℝ) (hq : q ∈ Icc s t) : q ∈ P.D.regular := by
    rw [hD]; exact ⟨hs₀.trans_le hq.1, hq.2.trans_lt htT⟩
  intro y
  exact ⟨P.S.scalar_lower_bound_persists P.isSmooth.isSolution hs.2 hreg hlo y,
    hub t ⟨ht₀.le, le_rfl⟩ y⟩

include hM hpos hD in
/-- Turn a polynomial pinching rate at actual scalar records into a uniform rate
for the scalar curvature at all late observation times, in remaining-time units. -/
theorem remainingTime_scalar_rate_of_record_rate {δ β C A B : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hβ : 0 < β) (hβδ : β ≤ δ)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hpin : PinchEstimateOn (traceFreeRicciNormSq P.S.scalar (ricciNorm P.S))
      P.S.scalar (pinchWeight P.S.scalar δ) C P.D.carrier)
    (hrecord : ∀ s ∈ Ico 0 T, ∀ p : M, IsScalarRecordAt P s p → B ≤ P.S.scalar s p →
      ∀ y : M, |P.S.scalar s y / P.S.scalar s p - 1| ≤ A * (P.S.scalar s p) ^ (-β)) :
    ∀ᶠ t in 𝓝[<] T, ∀ x : M,
      |(T - t) * P.S.scalar t x - 3 / 2| ≤ 4 * (A + 4 * C) * (T - t) ^ β := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : Nonempty M := hM.2.1.toNonempty
  let L := A + 4 * C
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hhist := tendsto_scalarHistoryMaximum_at_singularity P hT hM hD hpos
  have heta : Tendsto (fun t => L * (scalarHistoryMaximum P t) ^ (-β)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hβ).comp hhist).const_mul L
  have hqual := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) (1 / 2) (by norm_num)
  filter_upwards [eventually_history_floor_of_record_rate P hT hM hpos hD hrecord,
    heta.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4), (tendsto_atTop.mp hhist) 1,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin (a := T) (s := Iio T),
    hqual] with t hfloor hsmall hHlarge ht₀ htT hclose
  let Ht := scalarHistoryMaximum P t
  let η := L * Ht ^ (-β)
  let u := T - t
  change 1 ≤ Ht at hHlarge
  have hH : 0 < Ht := lt_of_lt_of_le zero_lt_one hHlarge
  have hu : 0 < u := sub_pos.mpr htT
  have hpow : 0 ≤ Ht ^ (-β) := Real.rpow_nonneg hH.le _
  have hη : 0 ≤ η := mul_nonneg hL hpow
  change η < 1 / 4 at hsmall
  have hsmall' : η ≤ 1 / 4 := hsmall.le
  have hless : A * Ht ^ (-β) ≤ η :=
    mul_le_mul_of_nonneg_right (by dsimp [L]; linarith only [hC]) hpow
  have hi (y : M) : (1 - η) * Ht ≤ P.S.scalar t y ∧ P.S.scalar t y ≤ Ht := by
    refine ⟨?_, (hfloor y).2⟩
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hless 1) hH.le).trans (hfloor y).1
  have hm : 0 < (1 - η) * Ht := mul_pos (by linarith only [hsmall]) hH
  have hhalf : Ht / 2 ≤ (1 - η) * Ht := by
    linarith only [mul_le_mul_of_nonneg_right hsmall' hH.le, hH]
  have hreact (q : ℝ) (hq : q ∈ Ico t T) (x : M) :
      2 * traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) q x ≤ η * P.S.scalar q x ^ 2 := by
    let R := P.S.scalar q x
    have hreg (v : ℝ) (hv : v ∈ Icc t q) : v ∈ P.D.regular := by
      rw [hD]; exact ⟨ht₀.trans_le hv.1, hv.2.trans_lt hq.2⟩
    have hlow : Ht / 2 ≤ R := hhalf.trans
      (P.S.scalar_lower_bound_persists P.isSmooth.isSolution hq.1 hreg (fun z => (hi z).1) x)
    have hR : 0 < R := (half_pos hH).trans_le hlow
    have hz := hpin q (P.D.regular_subset (hreg q ⟨hq.1, le_rfl⟩)) x
    change traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) q x / R ^ 2 ≤ C * R ^ (-δ) at hz
    have hh := relative_defect_after_floor hHlarge hlow hδ hδ'.le hβδ
    have hcap : 2 * (C * R ^ (-δ)) ≤ η := by
      change _ ≤ (A + 4 * C) * Ht ^ (-β)
      linarith only [mul_le_mul_of_nonneg_left hh hC, mul_nonneg hA hpow]
    have htensor := (div_le_iff₀ (sq_pos_of_pos hR)).mp hz
    change _ ≤ η * R ^ 2
    linarith only [htensor, mul_le_mul_of_nonneg_right hcap (sq_nonneg R)]
  obtain ⟨h1, h2⟩ := hamilton_remaining_time_of_relative_pinching hT hM hpos P hD
    ⟨ht₀, htT⟩ hm hH hη hi hreact
  have hscaled : 1 ≤ u * Ht := by
    let z : M := Classical.choice inferInstance
    have hc := hclose z
    rw [Real.dist_eq, abs_lt] at hc
    have htens := mul_le_mul_of_nonneg_left (hi z).2 hu.le
    change 1 ≤ (T - t) * Ht
    change (T - t) * P.S.scalar t z ≤ (T - t) * Ht at htens
    linarith only [hc.1, hc.2, htens]
  have hpower : Ht ^ (-β) ≤ u ^ β := by
    rw [Real.rpow_neg_eq_inv_rpow]
    apply Real.rpow_le_rpow (inv_nonneg.mpr hH.le) _ hβ.le
    rw [← one_div]
    exact (div_le_iff₀ hH).mpr hscaled
  intro x
  have herr := same_scale_barriers hu hη hsmall' (hi x).1 (hi x).2 h1 h2
  change |u * P.S.scalar t x - 3 / 2| ≤ 4 * L * u ^ β
  calc
    _ ≤ 4 * η := herr
    _ = 4 * L * Ht ^ (-β) := by dsimp [η]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
-- End of remainingTime_scalar_rate_of_record_rate

private theorem scaled_trace_free_bound {u R q C δ : ℝ}
    (hu : 0 < u) (hR : 0 < R) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hlo : 1 ≤ u * R) (hhi : u * R ≤ 2) (hp : q / R ^ 2 ≤ C * R ^ (-δ)) :
    u * Real.sqrt q ≤ 2 * Real.sqrt C * u ^ (δ / 2) := by
  have hpow : (R ^ (-(δ / 2))) ^ (2 : ℕ) = R ^ (-δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  have hs : Real.sqrt q ≤ Real.sqrt C * R ^ (-(δ / 2)) * R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, hpow]
    exact (div_le_iff₀ (sq_pos_of_pos hR)).mp hp
  have hpow' : R ^ (-(δ / 2)) ≤ u ^ (δ / 2) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    apply Real.rpow_le_rpow (inv_nonneg.mpr hR.le) _ (by positivity)
    rw [← one_div]
    exact (div_le_iff₀ hR).mpr hlo
  calc
    _ ≤ u * (Real.sqrt C * R ^ (-(δ / 2)) * R) := mul_le_mul_of_nonneg_left hs hu.le
    _ = (u * R) * (Real.sqrt C * R ^ (-(δ / 2))) := by ring
    _ ≤ 2 * (Real.sqrt C * u ^ (δ / 2)) :=
      mul_le_mul hhi (mul_le_mul_of_nonneg_left hpow' (Real.sqrt_nonneg _))
        (by positivity) (by norm_num)
    _ = _ := by ring

include hM hpos hD in
/-- The trace-free Ricci norm in units of remaining time decays at the square
root of the improved pinching rate, at every late point on the original flow. -/
theorem eventually_remainingTime_traceFreeRicci_rate {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hpin : PinchEstimateOn (traceFreeRicciNormSq P.S.scalar (ricciNorm P.S))
      P.S.scalar (pinchWeight P.S.scalar δ) C P.D.carrier) :
    ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * Real.sqrt
      (traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x) ≤
      2 * Real.sqrt C * (T - t) ^ (δ / 2) := by
  have hqual := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) (1 / 2) (by norm_num)
  filter_upwards [hqual, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
    self_mem_nhdsWithin (a := T) (s := Iio T)] with t ht ht₀ htT x
  have hc := ht x
  rw [Real.dist_eq, abs_lt] at hc
  have hlo : 1 ≤ (T - t) * P.S.scalar t x := by linarith only [hc.1, hc.2]
  have hhi : (T - t) * P.S.scalar t x ≤ 2 := by linarith only [hc.1, hc.2]
  have hp : 0 < P.S.scalar t x :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hlo) (sub_nonneg.mpr htT.le)
  exact scaled_trace_free_bound (sub_pos.mpr htT) hp hC hδ hlo hhi
    (hpin t (by rw [hD]; exact ⟨ht₀.le, htT⟩) x)
-- End of eventually_remainingTime_traceFreeRicci_rate

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Interpolation of covariant derivatives along geodesics -/

open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped _root_.Manifold ContDiff _root_.Topology

namespace RicciFlow.TensorInterpolation

/-- A derivative at the left endpoint is bounded by the size of a function at
both endpoints and a bound for its second derivative along the segment. -/
theorem norm_derivative_le_of_second_derivative_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f df ddf : ℝ → V}
    {r A B : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Icc 0 r, HasDerivAt f (df t) t)
    (hdf : ∀ t ∈ Icc 0 r, HasDerivAt df (ddf t) t)
    (h₂ : ∀ t ∈ Icc 0 r, ‖ddf t‖ ≤ B) (h₀ : ‖f 0‖ ≤ A) (hrf : ‖f r‖ ≤ A) :
    ‖df 0‖ ≤ 2 * A / r + B * r / 2 := by
  have hchange (t : ℝ) (ht : t ∈ Icc 0 r) : ‖df t - df 0‖ ≤ B * t := by
    simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hdf s hs).hasDerivWithinAt) (fun s hs => h₂ s (Ico_subset_Icc_self hs)) t ht
  let rem := fun t => f t - f 0 - t • df 0
  have hdrem (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt rem (df t - df 0) t := by
    simpa [rem, Pi.sub_def, id_def] using
      ((hf t ht).sub_const (f 0)).sub ((hasDerivAt_id t).smul_const (df 0))
  have hrem : ‖rem r‖ ≤ B * r ^ 2 / 2 := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r)
      (fun t ht => (hdrem t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdrem t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun t => B * t ^ 2 / 2) (B' := fun t => B * t)
    · simp [rem]
    · intro t
      have hpow := (((hasDerivAt_id t).pow 2).const_mul B).div_const 2
      convert hpow using 1
      · rfl
      · simp only [id_eq]
        ring
    · intro t ht
      exact hchange t (Ico_subset_Icc_self ht)
    · exact right_mem_Icc.mpr hr.le
  have hnorm : r * ‖df 0‖ ≤ 2 * A + B * r ^ 2 / 2 := by
    calc
      r * ‖df 0‖ = ‖r • df 0‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖(f r - f 0) - rem r‖ := by congr 1; dsimp [rem]; abel
      _ ≤ ‖f r - f 0‖ + ‖rem r‖ := norm_sub_le _ _
      _ ≤ ‖f r‖ + ‖f 0‖ + B * r ^ 2 / 2 := add_le_add (norm_sub_le _ _) hrem
      _ ≤ 2 * A + B * r ^ 2 / 2 := by linarith
  calc
    ‖df 0‖ ≤ (2 * A + B * r ^ 2 / 2) / r := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
    _ = 2 * A / r + B * r / 2 := by field_simp
-- End of norm_derivative_le_of_second_derivative_bound

section AlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Differentiating the evaluation of a smooth tensor on parallel fields along
a curve inserts its velocity in the first slot of the true covariant derivative. -/
theorem hasDerivAt_eval_parallel {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (γ : ℝ → M) (V : Fin s → (t : ℝ) → TangentSpace I (γ t)) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : ∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hpar : ∀ i, covDerivAlong g γ (V i) t = 0) :
    HasDerivAt (fun u => A (γ u) (fun i => V i u))
      (covStep g s A (γ t) (Fin.cons (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (fun i => V i t))) t := by
  have h := tensor_eval_deriv g A γ V t hγ hV
  have hz (i : Fin s) : A (γ t) (Function.update (fun a => V a t) i
      (covDerivAlong g γ (V i) t)) = 0 := by
    apply (A (γ t)).map_coord_zero (i := i)
    rw [Function.update_self, hpar]
  rw [covStep_apply]
  simpa only [hz, Finset.sum_const_zero, add_zero,
    Connection.LeviCivita_eq_leviCivitaConnectionOfMetric] using! h


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def components {s : ℕ} {x : M}
    (e : ι → TangentSpace I x) (T : Tensor0SSpace s I x) :
    EuclideanSpace ℝ (Fin s → ι) :=
  (EuclideanSpace.equiv (Fin s → ι) ℝ).symm (fun a => T (fun j => e (a j)))

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem components_norm {s : ℕ} (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (T : Tensor0SSpace s I x) :
    ‖components (I := I) b T‖ = √(normSq0S g x s T) := by
  rw [EuclideanSpace.norm_eq, normSq0S_identity_eq_sum_sq g x s b
    (metricInverseInBasis_of_orthonormal g b hb)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [Fintype ι] in
private theorem normSq_curry_basis_le [Finite ι] {s : ℕ} (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (T : Tensor0SSpace (s + 1) I x) (i : ι) :
    normSq0S g x s (tensor0SCurry s x T (b i)) ≤ normSq0S g x (s + 1) T := by
  let := Fintype.ofFinite ι
  rw [← normSq0S_curry_sum g x s b (metricInverseInBasis_of_orthonormal g b hb) T]
  apply Finset.single_le_sum (f := fun j : ι => normSq0S g x s (tensor0SCurry s x T (b j)))
    (fun j _ => ?_) (Finset.mem_univ i)
  rw [normSq0S_identity_eq_sum_sq g x s b (metricInverseInBasis_of_orthonormal g b hb)]
  positivity

private theorem hasDerivAt_euclidean {κ : Type*} [Finite κ]
    {f : ℝ → κ → ℝ} {v : κ → ℝ} {t : ℝ} (h : ∀ i, HasDerivAt (fun u => f u i) (v i) t) :
    letI := Fintype.ofFinite κ
    HasDerivAt (fun u => (EuclideanSpace.equiv κ ℝ).symm (f u))
      ((EuclideanSpace.equiv κ ℝ).symm v) t := by
  let := Fintype.ofFinite κ
  exact (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr h)

open Variation

omit [CompleteSpace E] [T2Space M] [Fintype ι] in
private theorem exists_parallel_basis_at {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 r)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ)
    (b : Module.Basis ι ℝ (TangentSpace I (γ 0)))
    (hb : ∀ i j, g.inner (γ 0) (b i) (b j) = if i = j then 1 else 0) :
    ∃ c : Module.Basis ι ℝ (TangentSpace I (γ t)),
      (∀ i, c i = parallelTransportSectionOnIcc g γ hγ hr (b i) t) ∧
      (∀ i j, g.inner (γ t) (c i) (c j) = if i = j then 1 else 0) := by
  rcases ht.1.eq_or_lt with heq | hpos
  · subst t
    exact ⟨b, fun _ => (parallelTransportSectionOnIcc_initial ..).symm, hb⟩
  · let P := parallelTransportLinearEquivOnIcc g γ hγ hpos
    refine ⟨b.map P, ?_, ?_⟩
    · intro i
      exact parallelTransportSectionOnIcc_eq_of_mem g γ hγ hpos hr (b i)
        ⟨hpos.le, le_rfl⟩ ht
    · intro i j
      exact (parallelTransportLinearEquivOnIcc_inner g γ hγ hpos (b i) (b j)).trans (hb i j)


omit [Fintype ι] in
/-- Along a geodesic whose initial velocity is a member of an orthonormal
basis, Taylor's estimate bounds the full Hilbert–Schmidt norm of the directional
covariant derivative. Only the tensor at the two endpoints and the covariant
Hessian along this one geodesic occur on the right. -/
theorem directional_norm_le_along_geodesic [Finite ι] {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) (hgeo : IsGeodesic g γ)
    (b : Module.Basis ι ℝ (TangentSpace I (γ 0)))
    (hb : ∀ i j, g.inner (γ 0) (b i) (b j) = if i = j then 1 else 0)
    (i : ι) (hv : mfderiv 𝓘(ℝ, ℝ) I γ 0 1 = b i)
    {r A B : ℝ} (hr : 0 < r)
    (h₀ : √(normSq0S g (γ 0) s (T (γ 0))) ≤ A)
    (h₁ : √(normSq0S g (γ r) s (T (γ r))) ≤ A)
    (h₂ : ∀ t ∈ Icc 0 r, √(normSq0S g (γ t) (s + 2)
      (covStep g (s + 1) (covStep g s T) (γ t))) ≤ B) :
    √(normSq0S g (γ 0) s (tensor0SCurry s (γ 0) (covStep g s T (γ 0)) (b i))) ≤
      2 * A / r + B * r / 2 := by
  let := Fintype.ofFinite ι
  let V := fun j : ι => parallelTransportSectionOnIcc g γ hγ hr (b j)
  let vel := fun t : ℝ => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  have hVdiff (j : ι) (t : ℝ) (ht : t ∈ Icc 0 r) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V j) t) t :=
    parallelTransportSectionOnIcc_differentiableAt g γ hγ hr (b j) ht
  have hVpar (j : ι) (t : ℝ) (ht : t ∈ Icc 0 r) : covDerivAlong g γ (V j) t = 0 :=
    parallelTransportSectionOnIcc_covDerivAlong g γ hγ hr (b j) ht
  have hveldiff (t : ℝ) : DifferentiableAt ℝ (chartRepAt (I := I) γ vel t) t :=
    MFDerivAlongCurve.velocity_coord_diff γ t (hγ t)
  have hvelpar (t : ℝ) : covDerivAlong g γ vel t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ t (hγ t) (hgeo t)
  have hvel (t : ℝ) (ht : t ∈ Icc 0 r) : vel t = V i t :=
    parallel_transport_unique_of_eq_at_point g γ le_rfl hγ vel (V i)
      (fun u _ => hveldiff u) (hVdiff i) (fun u _ => hvelpar u) (hVpar i)
      (left_mem_Icc.mpr hr.le) (by simpa [V, vel] using hv) t ht
  let dT := covStep g s T
  let ddT := covStep g (s + 1) dT
  let D := fun t => tensor0SCurry s (γ t) (dT (γ t)) (vel t)
  let DD := fun t =>
    tensor0SCurry s (γ t) (tensor0SCurry (s + 1) (γ t) (ddT (γ t)) (vel t)) (vel t)
  let f := fun t => components (I := I) (fun j => V j t) (T (γ t))
  let df := fun t => components (I := I) (fun j => V j t) (D t)
  let ddf := fun t => components (I := I) (fun j => V j t) (DD t)
  have hf (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt f (df t) t := by
    apply hasDerivAt_euclidean
    intro a
    change HasDerivAt (fun u => T (γ u) (fun k => V (a k) u)) ((D t) (fun k => V (a k) t)) t
    dsimp only [D]
    rw [tensor0S_curry_apply_cons]
    exact hasDerivAt_eval_parallel g T γ (fun k => V (a k)) t
      ((hγ t).mdifferentiableAt (by decide)) (fun k => hVdiff (a k) t ht)
      (fun k => hVpar (a k) t ht)
  have hdf (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt df (ddf t) t := by
    apply hasDerivAt_euclidean
    intro a
    change HasDerivAt (fun u => (D u) (fun k => V (a k) u)) ((DD t) (fun k => V (a k) t)) t
    simp only [D, DD, tensor0S_curry_apply_cons]
    let W : Fin (s + 1) → (u : ℝ) → TangentSpace I (γ u) := Fin.cons vel (fun k => V (a k))
    have hWdiff (k : Fin (s + 1)) : DifferentiableAt ℝ (chartRepAt (I := I) γ (W k) t) t := by
      exact Fin.cases (hveldiff t) (fun j => hVdiff (a j) t ht) k
    have hWpar (k : Fin (s + 1)) : covDerivAlong g γ (W k) t = 0 := by
      exact Fin.cases (hvelpar t) (fun j => hVpar (a j) t ht) k
    have hW (u : ℝ) : (fun k => W k u) = Fin.cons (vel u) (fun k => V (a k) u) := by
      funext k
      exact Fin.cases rfl (fun j => rfl) k
    simpa only [hW] using! hasDerivAt_eval_parallel g dT γ W t
      ((hγ t).mdifferentiableAt (by decide)) hWdiff hWpar
  have hframe (t : ℝ) (ht : t ∈ Icc 0 r) :
      ∃ c : Module.Basis ι ℝ (TangentSpace I (γ t)), (⇑c = fun j => V j t) ∧
        ∀ j k, g.inner (γ t) (c j) (c k) = if j = k then 1 else 0 := by
    obtain ⟨c, hc, hon⟩ := exists_parallel_basis_at hr ht g γ hγ b hb
    exact ⟨c, funext hc, hon⟩
  have hf_norm (t : ℝ) (ht : t ∈ Icc 0 r) : ‖f t‖ = √(normSq0S g (γ t) s (T (γ t))) := by
    obtain ⟨c, hc, hon⟩ := hframe t ht
    simpa only [f, ← hc] using components_norm g c hon (T (γ t))
  have hddf (t : ℝ) (ht : t ∈ Icc 0 r) : ‖ddf t‖ ≤ B := by
    obtain ⟨c, hc, hon⟩ := hframe t ht
    have hv' : vel t = c i := (hvel t ht).trans (congrFun hc i).symm
    change ‖components (I := I) (fun j => V j t) (DD t)‖ ≤ B
    rw [← hc, components_norm g c hon]
    dsimp only [DD]
    rw [hv']
    refine (Real.sqrt_le_sqrt (le_trans (normSq_curry_basis_le g c hon _ i)
      (normSq_curry_basis_le g c hon _ i))).trans (h₂ t ht)
  have hmain := norm_derivative_le_of_second_derivative_bound hr hf hdf hddf
    ((hf_norm 0 (left_mem_Icc.mpr hr.le)).trans_le h₀)
    ((hf_norm r (right_mem_Icc.mpr hr.le)).trans_le h₁)
  have hV0 : (fun j => V j 0) = ⇑b := by funext j; exact parallelTransportSectionOnIcc_initial ..
  change ‖components (I := I) (fun j => V j 0) (D 0)‖ ≤ _ at hmain
  simpa only [hV0, components_norm g b hb, D, vel, hv, dT] using hmain
-- End of directional_norm_le_along_geodesic

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem smooth_geodesic_of_complete (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (x : M) (v : TangentSpace I x) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧ IsGeodesic g γ ∧ γ 0 = x ∧
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun p w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g p w
  obtain ⟨γ, hgeo, hstart, hv, hcont⟩ :=
    Exponential.exists_complete_geodesic_at_velocity g hnorm x v
  exact ⟨γ, (Exponential.isGeodesic_contMDiff g hgeo hcont).of_le (by decide), hgeo, hstart, hv⟩

/-- On a complete positive-dimensional Riemannian manifold, uniform bounds on a
tensor and its full second covariant derivative control its first derivative at
every point, for every positive trial length. All three norms are Hilbert–Schmidt. -/
theorem gradient_norm_le_of_complete {s : ℕ} (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g)
    (T : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {A B : ℝ} (hT : ∀ y, √(normSq0S g y s (T y)) ≤ A)
    (hH : ∀ y, √(normSq0S g y (s + 2) (covStep g (s + 1) (covStep g s T) y)) ≤ B)
    (x : M) {r : ℝ} (hr : 0 < r) :
    √(normSq0S g x (s + 1) (covStep g s T x)) ≤
      √(Module.finrank ℝ E : ℝ) * (2 * A / r + B * r / 2) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let d := 2 * A / r + B * r / 2
  have hd : 0 ≤ d := by
    have hA := (Real.sqrt_nonneg _).trans (hT x)
    have hB := (Real.sqrt_nonneg _).trans (hH x)
    dsimp only [d]
    positivity
  have hdir (i) : √(normSq0S g x s (tensor0SCurry s x (covStep g s T x) (b i))) ≤ d := by
    obtain ⟨γ, hγ, hgeo, hstart, hv⟩ := smooth_geodesic_of_complete g hg x (b i)
    subst x
    exact directional_norm_le_along_geodesic g T γ hγ hgeo b hb i hv hr
      (hT _) (hT _) (fun t _ => hH _)
  have hs : normSq0S g x (s + 1) (covStep g s T x) ≤ (Module.finrank ℝ E : ℝ) * d ^ 2 := by
    rw [← normSq0S_curry_sum g x s b (metricInverseInBasis_of_orthonormal g b hb)]
    calc
      _ ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), d ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsq := sq_le_sq' ((neg_nonpos.mpr hd).trans (Real.sqrt_nonneg _)) (hdir i)
        simpa only [Real.sq_sqrt (normSq0S_nonneg ..)] using hsq
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hd] using Real.sqrt_le_sqrt hs
-- End of gradient_norm_le_of_complete

end AlongCurve

end RicciFlow.TensorInterpolation

end

section

/-! # Contracted Bianchi and the gradient of the trace-free Ricci tensor -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open Curvature Connection Operator
open scoped _root_.Manifold ContDiff

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In an orthonormal basis, tracing the first two slots sums their diagonal. -/
theorem trace_eq_sum_diagonal {s : ℕ} (g : SmoothRiemannianMetric I M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (S : Tensor0SSpace (s + 2) I x) (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0SAt g S v = ∑ i, S (metricTraceInput (b i) (b i) v) := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, identityInvMetric_apply_self, one_mul]
  · intro j _ hji
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
  · simp

/-- The Hilbert–Schmidt norm squared of a trace costs at most the dimension,
independently of the rank of the remaining tensor. -/
theorem normSq_trace_le_finrank_mul {s : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (S : Tensor0SSpace (s + 2) I x) :
    normSq0S g x s (metricTraceFirstTwo0STensor g S) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (s + 2) S := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let d : ℝ := Module.finrank ℝ E
  let c := fun (i j : ι) (a : Fin s → ι) => S (metricTraceInput (b i) (b j) (fun k => b (a k)))
  have hs : normSq0S g x (s + 2) S = ∑ i : ι, ∑ j : ι, ∑ a : Fin s → ι, c i j a ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq g x _ b (metricInverseInBasis_of_orthonormal g b hb),
      sum_fin_succ_fun (s + 1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_fin_succ_fun s]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [component0S_apply]
    dsimp only [c]
    congr 1
    funext k
    exact Fin.cases rfl (fun m => Fin.cases rfl (fun _ => rfl) m) k
  have hcs (a : Fin s → ι) : (∑ i : ι, c i i a) ^ 2 ≤ d * ∑ i : ι, c i i a ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => c i i a)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, d, ι] using! hh
  rw [hs, normSq0S_identity_eq_sum_sq g x s b (metricInverseInBasis_of_orthonormal g b hb)]
  calc
    _ = ∑ a : Fin s → ι, (∑ i : ι, c i i a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [component0S_apply, metricTraceFirstTwo0STensor_apply, trace_eq_sum_diagonal g b hb]
    _ ≤ ∑ a : Fin s → ι, d * ∑ i : ι, c i i a ^ 2 := Finset.sum_le_sum fun a _ => hcs a
    _ = d * ∑ i : ι, ∑ a : Fin s → ι, c i i a ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun j : ι => ∑ a : Fin s → ι, c i j a ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
-- End of normSq_trace_le_finrank_mul

variable [CompleteSpace E] [T2Space M]

/-- The trace-free Ricci tensor in dimension three as a smooth covariant
two-tensor field. The factor is fixed at one third. -/
noncomputable def field (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  metricRicci g - (1 / 3 : ℝ) •
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)

theorem field_apply (g : SmoothRiemannianMetric I M) (x : M) :
    field g x = metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x := by
  simp only [field, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, metricRicci_apply, tensor0SField_smulByFun_apply, smul_smul]
  ring_nf

private theorem derivative_scalar_metric (g : SmoothRiemannianMetric I M) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)) =
      MultilinearSection.product (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
        (duSec (metricScalarAt g) (metricScalar_smooth g)) (metricTensorField g) := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique
    (PDE.RicciFlow.iterCov_realizes g _ 0)
  apply nabla_smul_metric (leviCivitaConnectionOfMetric g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (metricScalarAt g) (metricScalar_smooth g)
  intro p v
  rw [duSec_apply, differential1FormFun_apply_eq_mvfderiv]

private theorem derivative_scalar_metric_component (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g))
      x (vec3 u v w) =
    differential1FormFun (I := I) (metricScalarAt g) x (fun _ : Fin 1 => u) * g.inner x v w := by
  rw [derivative_scalar_metric]
  change Bundle.continuousMultilinearMap.productFun
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x
      ((duSec (metricScalarAt g) (metricScalar_smooth g)) x))
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x (metricTensorField g x)) (vec3 u v w) = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1

/-- Contracted Bianchi in the trace-free form used on a three-dimensional
record slice. The Ricci differential and metric compatibility are derived for
the given metric. The formula with the fixed one-third coefficient in fact
holds independently of its dimension. -/
theorem differential_eq_six_trace (g : SmoothRiemannianMetric I M) (x : M) :
    differential1FormFun (I := I) (metricScalarAt g) x =
      (6 : ℝ) • metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  apply ContinuousMultilinearMap.ext
  intro v
  let dR := differential1FormFun (I := I) (metricScalarAt g) x
  have hals (i) : metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => b i) =
      (1 / 6 : ℝ) * dR (fun _ : Fin 1 => b i) := by
    have hRic := metricRicci_divergence g x (b i)
    rw [trace_eq_sum_diagonal g b hb] at hRic
    rw [field, covStep_sub, covStep_smul, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply, trace_eq_sum_diagonal g b hb]
    simp only [Tensor.RicciIdentity.metricTraceInput_one_eq_vec3] at hRic ⊢
    simp only [_root_.sub_apply, _root_.smul_apply,
      smul_eq_mul, derivative_scalar_metric_component g, hb, Finset.sum_sub_distrib]
    have hdiag : (∑ j, (1 / 3 : ℝ) *
        (dR (fun _ : Fin 1 => b j) * (if j = i then 1 else 0))) =
        (1 / 3 : ℝ) * dR (fun _ : Fin 1 => b i) := by simp
    change (∑ j, metricNablaRic g x (vec3 (b j) (b j) (b i))) - _ = _
    rw [hdiag, hRic]
    dsimp only [dR]
    ring
  have hlin (w : TangentSpace I x) :
      metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => w) =
        (1 / 6 : ℝ) * dR (fun _ : Fin 1 => w) := by
    let e := continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ
    have he := b.ext (f₂ := ((1 / 6 : ℝ) • e dR).toLinearMap)
      (f₁ := (e (metricTraceFirstTwo0STensor g (covStep g 2 (field g) x))).toLinearMap)
      (fun i => by
        change metricTraceFirstTwo0STensor _ _ _ = (1 / 6 : ℝ) * dR _
        rw [metricTraceFirstTwo0STensor_apply]
        exact hals i)
    rw [← metricTraceFirstTwo0STensor_apply]
    exact LinearMap.congr_fun he w
  have hv : v = fun _ : Fin 1 => v 0 := by funext i; fin_cases i; rfl
  rw [hv]
  change dR (fun _ : Fin 1 => v 0) =
    6 * metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) (fun _ : Fin 1 => v 0)
  rw [metricTraceFirstTwo0STensor_apply, hlin]
  ring
-- End of differential_eq_six_trace

/-- The pointwise scalar-gradient estimate obtained by tracing the first two
slots of the derivative of the trace-free Ricci tensor. -/
theorem differential_norm_le (g : SmoothRiemannianMetric I M) (x : M) :
    √(normSq0S g x 1 (differential1FormFun (I := I) (metricScalarAt g) x)) ≤
      6 * √(Module.finrank ℝ E : ℝ) * √(normSq0S g x 3 (covStep g 2 (field g) x)) := by
  rw [differential_eq_six_trace, normSq0S_smul]
  have hh := Real.sqrt_le_sqrt (normSq_trace_le_finrank_mul g x (covStep g 2 (field g) x))
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hh
  rw [Real.sqrt_mul (by norm_num)]
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6), mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)
-- End of differential_norm_le

end RicciFlow.TraceFreeRicci

end

section

/-! # Tracing the curvature Hessian on a three-dimensional slice -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open Curvature Connection Operator
open scoped _root_.Manifold ContDiff

noncomputable section

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompleteSpace E] [T2Space M]

/-- The sharp trace bound persists after covariant differentiation to any order. -/
theorem normSq_iterCov_trace_le {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2)) (k : ℕ) (x : M) :
    normSq0S g x (s + k) (iterCov g s (metricTraceFirstTwoField g S) k x) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (s + 2 + k) (iterCov g (s + 2) S k x) := by
  obtain ⟨e, he⟩ := PDE.RicciFlow.Perelman.CanonicalNeighborhood.exists_iterCov_metricTrace g S k
  rw [he, metricTraceFirstTwoField_apply, Tensor0SField.domDomCongr_apply]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have h := normSq_trace_le_finrank_mul g x ((iterCov g (s + 2) S k x).domDomCongr e)
  rw [normSq0S_domDomCongr g x b (metricInverseInBasis_of_orthonormal g b hb)] at h
  exact h
-- End of normSq_iterCov_trace_le

/-- Ricci is one contraction of the four-covariant curvature tensor. With all
derivative indices included in the Hilbert–Schmidt norm, this costs at most
the square root of the dimension at every order. -/
theorem normSq_iterCov_ricci_le {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x (2 + k) (iterCov g 2 (metricRicci g) k x) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x) := by
  classical
  let S := Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
    PDE.RicciFlow.rm04TraceSlots (metricRm04 g)
  have heq : metricRicci g = metricTraceFirstTwoField g S := by
    apply DFunLike.ext
    intro y
    rw [metricRicci_apply, metricTraceFirstTwoField_apply]
    exact PDE.RicciFlow.metricRicci_eq_trace g y
  rw [heq]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have h := normSq_iterCov_trace_le g S k x
  rw [show normSq0S g x (4 + k) (iterCov g 4 S k x) = _ from
    normSq0S_iterCov_domDomCongr g PDE.RicciFlow.rm04TraceSlots (metricRm04 g) k x b
      (metricInverseInBasis_of_orthonormal g b hb)] at h
  exact h
-- End of normSq_iterCov_ricci_le

private theorem covStep_trace {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2)) :
    covStep g s (metricTraceFirstTwoField g S) =
      metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (traceNablaShuffle s) (covStep g (s + 2) S)) := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique (PDE.RicciFlow.iterCov_realizes g _ 0)
  exact nablaRealizes_metricTraceFirstTwo _ g (leviCivitaConnectionOfMetric_isMetricCompatible g)
    S _ (PDE.RicciFlow.iterCov_realizes g S 0)

private theorem covStep_product_metric {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep g (s + 2) (tensor0SFieldProduct ∞ S (metricTensorField g)) =
      Tensor0SField.domDomCongr ∞ (leibnizLeftEquiv s 2)
        (tensor0SFieldProduct ∞ (covStep g s S) (metricTensorField g)) := by
  have h := iterCov_product_one g S (metricTensorField g)
  rw [iterCov_metric_zero g 0] at h
  simpa only [tensor0SField_product_zero, Tensor0SField.domDomCongr_zero, add_zero] using! h

private abbrev scalarTrace (g : SmoothRiemannianMetric I M) :=
  metricTraceFirstTwoField (s := 0) g (metricRicci g)

private theorem scalarTrace_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 0 → TangentSpace I x) : scalarTrace g x v = metricScalarAt g x := by
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  rw [hv, scalarTrace, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply, traceFirstTwo_elim0, metricRicci_apply]
  rfl

private theorem scalar_metric_eq_product (g : SmoothRiemannianMetric I M) :
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g) =
    tensor0SFieldProduct ∞ (scalarTrace g) (metricTensorField g) := by
  apply DFunLike.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensor0SField_smulByFun_apply]
  change (metricScalarAt g x) * metricTensorField g x v = _
  simpa only [scalarTrace_apply] using!
    (tensor0SField_product_apply (scalarTrace g) (metricTensorField g) x v).symm

private abbrev leftPair (x : M) (S : Tensor0SSpace 4 I x) (u v : TangentSpace I x) :=
  tensor0SCurry 2 x (tensor0SCurry 3 x S u) v

private theorem trace_hessian (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    covStep g 1 (covStep g 0 (scalarTrace g)) x (vec2 u v) =
      metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [scalarTrace, covStep_trace, covStep_trace, covStep_domDomCongr,
    metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    trace_eq_sum_diagonal g b hb, ← traceFirstTwo_elim0,
    trace_eq_sum_diagonal g b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tensor0SField.domDomCongr_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  unfold leftPair
  rw [tensor0S_curry_apply_cons, tensor0S_curry_apply_cons]
  apply congrArg ((iterCov g 2 (metricRicci g) 2) x)
  funext j
  fin_cases j <;> rfl


private theorem scalar_metric_hessian (g : SmoothRiemannianMetric I M) :
    iterCov g 2 (tensor0SFieldProduct ∞ (scalarTrace g) (metricTensorField g)) 2 =
      tensor0SFieldProduct ∞ (covStep g 1 (covStep g 0 (scalarTrace g))) (metricTensorField g) := by
  change covStep g 3 (covStep g 2 _) = _
  have he0 : leibnizLeftEquiv 0 2 = Equiv.refl _ := rfl
  have he1 : leibnizLeftEquiv 1 2 = Equiv.refl _ := rfl
  rw [covStep_product_metric, he0, Tensor0SField.domDomCongr_refl,
    covStep_product_metric, he1, Tensor0SField.domDomCongr_refl]

/-- Fix the two derivative directions. The remaining two-tensor in the Hessian
of the trace-free Ricci tensor is the trace-free part of the Ricci Hessian. -/
private theorem hessian_component_trace_free (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    leftPair x (iterCov g 2 (field g) 2 x) u v =
      leftPair x (iterCov g 2 (metricRicci g) 2 x) u v -
        (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) •
          metricTensorField g x := by
  have hsplit : iterCov g 2 (field g) 2 = iterCov g 2 (metricRicci g) 2 -
      (1 / 3 : ℝ) • tensor0SFieldProduct ∞ (covStep g 1 (covStep g 0 (scalarTrace g)))
        (metricTensorField g) := by
    rw [field, scalar_metric_eq_product, iterCov_sub, Geometry.Tensor.iterCov_smul,
      scalar_metric_hessian]
  apply ContinuousMultilinearMap.ext
  intro w
  let slots : Fin 4 → TangentSpace I x := Fin.cons u (Fin.cons v w)
  let R := covStep g 1 (covStep g 0 (scalarTrace g))
  have hprod : tensor0SFieldProduct ∞ R (metricTensorField g) x slots =
      R x (vec2 u v) * metricTensorField g x w := by
    have hi : (slots ∘ Fin.castAdd 2) = vec2 u v := by funext a; fin_cases a <;> rfl
    have hj : (slots ∘ Fin.natAdd 2) = w := by funext a; fin_cases a <;> rfl
    simpa only [hi, hj] using! tensor0SField_product_apply R (metricTensorField g) x slots
  change (leftPair x (iterCov g 2 (field g) 2 x) u v) w =
    (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) w -
      (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) *
        (metricTensorField g x) w
  rw [hsplit]
  unfold leftPair
  rw [tensor0S_curry_apply_cons, tensor0S_curry_apply_cons,
    tensor0S_curry_apply_cons, tensor0S_curry_apply_cons]
  change (iterCov g 2 (metricRicci g) 2 x) slots -
    (1 / 3 : ℝ) * tensor0SFieldProduct ∞ R (metricTensorField g) x slots =
    (iterCov g 2 (metricRicci g) 2 x) slots -
      (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) *
        (metricTensorField g x) w
  rw [hprod, ← trace_hessian g x u v]
  dsimp only [R]
  ring

/-- In dimension three the orthogonal projection removing the metric trace can
only decrease the size of the covariant Hessian. -/
theorem normSq_hessian_le_ricci (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    normSq0S g x 4 (iterCov g 2 (field g) 2 x) ≤
      normSq0S g x 4 (iterCov g 2 (metricRicci g) 2 x) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  rw [← normSq0S_curry_sum g x 3 b hinv, ← normSq0S_curry_sum g x 3 b hinv]
  apply Finset.sum_le_sum
  intro i _
  rw [← normSq0S_curry_sum g x 2 b hinv, ← normSq0S_curry_sum g x 2 b hinv]
  apply Finset.sum_le_sum
  intro j _
  change normSq0S g x 2 (leftPair x (iterCov g 2 (field g) 2 x) (b i) (b j)) ≤ _
  rw [hessian_component_trace_free]
  change normSq0S g x 2 (_ - _ • metricTensor0S g x) ≤ _
  rw [normSq0S_sub_smul_metricTensor0S, hdim]
  push_cast
  nlinarith [sq_nonneg (metricTracePair0SAt g
    (leftPair x (iterCov g 2 (metricRicci g) 2 x) (b i) (b j)))]
-- End of normSq_hessian_le_ricci

/-- Shi measures derivatives of the full four-covariant Riemann tensor. The
squared norm of the Hessian of the trace-free Ricci tensor costs at most three
times that quantity on a three-dimensional slice. -/
theorem normSq_hessian_le_three_curvature (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    normSq0S g x 4 (iterCov g 2 (field g) 2 x) ≤
      3 * normSq0S g x 6 (iterCov g 4 (metricRm04 g) 2 x) := by
  apply (normSq_hessian_le_ricci g hdim x).trans
  simpa only [hdim, Nat.cast_ofNat] using normSq_iterCov_ricci_le (k := 2) g x
-- End of normSq_hessian_le_three_curvature

end RicciFlow.TraceFreeRicci

end

end

section

/-!
# Ricci curvature along one minimizing segment

We use the sine-field second variation in Hamilton, *Three-manifolds with
positive Ricci curvature*, Theorem 15.1. The ambient comparison library's
`bonnet_myers_length_le_of_ricci_bound` takes a lower Ricci bound on the whole
manifold. The parallel-frame and minimization interface, and the verification of
nonnegativity of the sine fields, follow its original proof (© 2026 the
DifferentialGeometry contributors, Apache 2.0, revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342). Here the bound is imposed on
the tangent to the geodesic segment.
-/

namespace RicciFlow.Geometry.Comparison

open MeasureTheory Set Real

private theorem integral_half_turn (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L)
    (hf : ∫ s in (0 : ℝ)..π, f s = π / 2) :
    ∫ t in (0 : ℝ)..L, f (π * t / L) = L / 2 := by
  have harg : ∀ t : ℝ, π * t / L = (π / L) * t := fun _ => by ring
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_left f (div_pos pi_pos hL).ne',
    mul_zero, div_mul_cancel₀ _ hL.ne', hf, smul_eq_mul]
  field_simp

/-- An index integral testing only the Ricci curvature sampled along the segment. -/
private theorem sine_index_upper {L m K : ℝ} (hL : 0 < L) (q : ℝ → ℝ)
    (hq : IntervalIntegrable q volume 0 L)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, m * K ≤ q t) :
    (∫ t in (0 : ℝ)..L,
      m * (π / L)^2 * cos (π * t / L)^2 - sin (π * t / L)^2 * q t) ≤
      m * (L / 2) * ((π / L)^2 - K) := by
  have hc : Continuous (fun t : ℝ => cos (π * t / L)^2) := by fun_prop
  have hs : Continuous (fun t : ℝ => sin (π * t / L)^2) := by fun_prop
  have hcos := hc.intervalIntegrable (μ := volume) 0 L
  have hsin := hs.intervalIntegrable (μ := volume) 0 L
  have left := (hcos.const_mul (m * (π / L)^2)).sub (hq.continuousOn_mul hs.continuousOn)
  have right := (hcos.const_mul (m * (π / L)^2)).sub (hsin.const_mul (m * K))
  have hcosInt : ∫ t in (0 : ℝ)..L, cos (π * t / L)^2 = L / 2 :=
    integral_half_turn (fun t => cos t ^ 2) hL (by simp [integral_cos_sq])
  have hsinInt : ∫ t in (0 : ℝ)..L, sin (π * t / L)^2 = L / 2 :=
    integral_half_turn (fun t => sin t ^ 2) hL (by simp [integral_sin_sq])
  calc
    _ ≤ ∫ t in (0 : ℝ)..L,
        m * (π / L)^2 * cos (π * t / L)^2 - (m * K) * sin (π * t / L)^2 := by
      apply intervalIntegral.integral_mono_on hL.le left right
      intro t ht
      exact sub_le_sub_left (by
        rw [mul_comm (m * K)]
        exact mul_le_mul_of_nonneg_left (hbound t ht) (sq_nonneg _)) _
    _ = _ := by
      rw [intervalIntegral.integral_sub (hcos.const_mul _) (hsin.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcosInt, hsinInt]
      ring


open Manifold Bundle
open scoped _root_.Topology _root_.Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A unit-speed minimizing segment with Ricci curvature at least `(n - 1)K`
in its tangent direction has length at most `π / √K`. The frame and
integrability hypotheses are those of the sine-field second variation. -/
theorem bonnetMyers_length_le_of_ricci_along
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L : ℝ} (hL : 0 < L)
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) {K : ℝ}
    (hK : 0 < K)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L, g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (hRicAlong : ∀ t ∈ Set.Icc (0 : ℝ) L,
      ((Module.finrank ℝ E : ℝ) - 1) * K ≤
        ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    (hIntegrandSum : ∀ i : Fin (Module.finrank ℝ E - 1),
      IntervalIntegrable
        (fun t : ℝ => indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
        MeasureTheory.volume 0 L)
    (hRicIntegrable : IntervalIntegrable
      (fun t : ℝ => ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
      MeasureTheory.volume 0 L)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Set.Icc 0 L) →
      η 0 = γ 0 → η L = γ L →
      arcLength (I := I) g γ 0 L ≤ arcLength (I := I) g η 0 L)
    (hVbundle : ∀ i : Fin (Module.finrank ℝ E - 1),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
        (fun t : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)))) :
    L ≤ Real.pi / Real.sqrt K := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hupper := sine_index_upper hL _ hRicIntegrable hRicAlong
  rw [← sum_index_form_frame_evaluation (I := I) g γ hL uPrime huPrimeEq
    hUnit e heDiff hParallel hON hPerp hIntegrandSum] at hupper
  have h_each_nonneg : ∀ i : Fin (Module.finrank ℝ E - 1),
      0 ≤ indexForm (I := I) g γ 0 L
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) := by
    intro i
    have hUnit_mfd : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1 := by
      intro t ht
      rw [huPrimeEq t ht]
      exact hUnit t ht
    have hVperp : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 0 := by
      intro t ht
      rw [huPrimeEq t ht, SectionAlongCurve.smulFun_toFun]
      rw [show (g.inner (γ t)) (Real.sin (Real.pi * t / L) • (e i).toFun t)
            = Real.sin (Real.pi * t / L) • (g.inner (γ t)) ((e i).toFun t) from
          map_smul (g.inner (γ t)) _ _]
      with_unfolding_all
        change Real.sin (Real.pi * t / L) *
          g.inner (γ t) ((e i).toFun t) (uPrime t) = 0
        rw [hPerp t ht i, mul_zero]
    refine indexForm_nonneg_of_minimising_geodesic
      (I := I) g γ L
      (fun t => (SectionAlongCurve.smulFun
        (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun t)
      hL.le (hVbundle i) hgeo hmin hUnit_mfd hVperp ?_ ?_
    · simp [SectionAlongCurve.smulFun_toFun, Real.sin_zero]
    · have hL_ne : L ≠ 0 := ne_of_gt hL
      have h_arg : Real.pi * L / L = Real.pi := by field_simp
      simp [SectionAlongCurve.smulFun_toFun, h_arg, Real.sin_pi]
  have h_sum_nonneg :
      (0 : ℝ) ≤ ∑ i : Fin (Module.finrank ℝ E - 1),
          indexForm (I := I) g γ 0 L
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) :=
    Finset.sum_nonneg (fun i _ => h_each_nonneg i)
  have hm : 0 < (Module.finrank ℝ E : ℝ) - 1 := by
    have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hproduct := h_sum_nonneg.trans hupper
  have hfreq : 0 ≤ (π / L)^2 - K :=
    nonneg_of_mul_nonneg_right hproduct (mul_pos hm (by linarith : 0 < L / 2))
  have hsqrt : √K ≤ π / L := by
    nlinarith [Real.sq_sqrt hK.le, Real.sqrt_nonneg K, div_pos pi_pos hL]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hK)).2 (by
    simpa [mul_comm] using (le_div_iff₀ hL).1 hsqrt)

end RicciFlow.Geometry.Comparison

end

section

/-! # A Ricci lower bound on one ball in a complete manifold -/

open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The sine-field length estimate for an actual smooth, unit-speed minimizing
geodesic. Parallel fields and the required integrability are supplied here. -/
theorem length_le_of_unit_minimizer (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesic g γ) {L K : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hn : 2 ≤ Module.finrank ℝ E)
    (hunit : ∀ t, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1)
    (hRic : ∀ t ∈ Icc 0 L, ((Module.finrank ℝ E : ℝ) - 1) * K ≤
      ricciTensor g (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = γ 0 → η L = γ L → arcLength g γ 0 L ≤ arcLength g η 0 L) :
    L ≤ Real.pi / √K := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let vel := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  obtain ⟨e, heDiff, hpar, hON, hperp, hbundle⟩ :=
    exists_parallel_perp_frame g γ hγ hL (hgeo.isGeodesicOn _) (hunit 0)
  have hcont : Continuous (fun t => ricciTensor g (γ t) (vel t) (vel t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h := tensor_eval_deriv g (metricRicci g) γ (fun _ => vel) t
      ((hγ t).mdifferentiableAt (by decide))
      (fun _ => MFDerivAlongCurve.velocity_coord_diff γ t ((hγ t).of_le (by decide)))
    have hr : (fun t => metricRicci g (γ t) (fun _ : Fin 2 => vel t)) =
        (fun t => ricciTensor g (γ t) (vel t) (vel t)) := by
      funext s
      rw [metricRicci_apply, ← metricRicciAt_apply_eq_ricciTensor]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [← hr]
    exact h.continuousAt
  refine bonnetMyers_length_le_of_ricci_along g γ hL (hgeo.isGeodesicOn _) hK hn vel
    (fun _ _ => rfl) (fun t _ => hunit t) hRic e heDiff hpar hON hperp ?_
    (hcont.intervalIntegrable 0 L) hmin ?_
  · exact indexFormIntegrand_intervalIntegrable g γ L hL
      ((hγ.of_le (by decide)).contMDiffOn) e heDiff hpar
  · intro i
    have χ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => Real.sin (Real.pi * t / L)) :=
      contMDiff_iff_contDiff.mpr
        (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const L))
    exact (contMDiff_smul_bundleField hγ χ (hbundle i)).of_le (by simp)
-- End of length_le_of_unit_minimizer

variable [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem radial_bound_with_metric
    {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [T2Space (TangentBundle I N)] [SigmaCompactSpace N] [ConnectedSpace N]
    [RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N] [CompleteSpace N]
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
    (g : SmoothRiemannianMetric I N) (hnorm : IsMetricNorm g) (p : N)
    (hn : 2 ≤ Module.finrank ℝ E) {L K : ℝ} (hK : 0 < K) (hL : Real.pi / √K < L)
    (hRic : ∀ y, edist p y ≤ ENNReal.ofReal L → ∀ v : TangentSpace I y, g.inner y v v = 1 →
      ((Module.finrank ℝ E : ℝ) - 1) * K ≤ ricciTensor g y v v) (y : N) :
    edist p y ≤ ENNReal.ofReal (Real.pi / √K) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hLpos : 0 < L := lt_trans (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK)) hL
  have hrad (z : N) (hz : edist p z ≤ ENNReal.ofReal L) :
      edist p z ≤ ENNReal.ofReal (Real.pi / √K) := by
    by_cases hpz : p = z
    · simp [hpz]
    obtain ⟨γ, l, hl, h0, hend, hc, hg, hu, hmin, hd⟩ :=
      Exponential.exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hnorm p z hpz
    rw [← IsRiemannianManifold.out (I := I)] at hd
    have hlL : l ≤ L := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hd ▸ hz)
    have hcurve (t : ℝ) (ht : t ∈ Icc 0 l) : edist p (γ t) ≤ ENNReal.ofReal L := by
      rw [← h0, IsRiemannianManifold.out (I := I)]
      have hlen : arcLength g γ 0 t = t := by simp [arcLength, hu]
      apply (riemannianEDist_le_arcLength g ht.1 ((hc.of_le (by decide)).contMDiffOn)
        (fun s _ => hnorm (γ s) _)).trans
      rw [hlen]
      exact ENNReal.ofReal_le_ofReal (ht.2.trans hlL)
    rw [hd]
    exact ENNReal.ofReal_le_ofReal (length_le_of_unit_minimizer g γ hc hg hl hK hn hu
      (fun t ht => hRic (γ t) (hcurve t ht) _ (hu t)) hmin)
  by_cases hy : edist p y ≤ ENNReal.ofReal L
  · exact hrad y hy
  · obtain ⟨z, hz⟩ : ENNReal.ofReal L ∈ range (fun z : N => edist p z) :=
      intermediate_value_univ p y (continuous_const.edist continuous_id) ⟨by simp, le_of_not_ge hy⟩
    change edist p z = _ at hz
    have h := hrad z hz.le
    rw [hz] at h
    exact False.elim ((not_le.mpr hL) ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On a connected complete manifold of dimension at least two, a Ricci lower
bound on the closed ball of radius L > π/√K about p bounds every distance from
p by π/√K. Only unit vectors in that ball enter the hypothesis. -/
theorem riemannianEDist_le_of_ricci_on_marked_ball (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (p : M) (hn : 2 ≤ Module.finrank ℝ E)
    {L K : ℝ} (hK : 0 < K) (hL : Real.pi / √K < L)
    (hRic : ∀ y, riemannianEDistOf g p y ≤ ENNReal.ofReal L →
      ∀ v : TangentSpace I y, g.inner y v v = 1 →
        ((Module.finrank ℝ E : ℝ) - 1) * K ≤ ricciTensor g y v v) (y : M) :
    riemannianEDistOf g p y ≤ ENNReal.ofReal (Real.pi / √K) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  exact radial_bound_with_metric g hnorm p hn hK hL hRic y
-- End of riemannianEDist_le_of_ricci_on_marked_ball

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
/-- Integrate a uniform bound for the metric norm of a smooth differential
along an actual minimizing geodesic of the complete metric. -/
theorem abs_sub_le_gradient_bound_mul_distance [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {G : ℝ} (hgrad : ∀ x, √(normSq0S g x 1 (differential1FormFun (I := I) f x)) ≤ G)
    (p y : M) : |f y - f p| ≤ G * (riemannianEDistOf g p y).toReal := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  by_cases hpy : p = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg ((Real.sqrt_nonneg _).trans (hgrad p)) ENNReal.toReal_nonneg
  obtain ⟨γ, l, hl, h0, hend, hc, _, hu, _, hd⟩ :=
    Exponential.exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hnorm p y hpy
  let vel := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  let slope := fun t => differential1FormFun (I := I) f (γ t) (fun _ => vel t)
  have hdif (t : ℝ) : HasDerivAt (f ∘ γ) (slope t) t := by
    have h := mfderiv_comp t ((hf.mdifferentiable (by simp)) (γ t))
      ((hc.mdifferentiable (by simp)) t)
    rw [mfderiv_eq_fderiv] at h
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
    have he : deriv (f ∘ γ) t = slope t := by
      simpa only [slope, vel, differential1FormFun_apply_eq_mvfderiv, mvfderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
    rw [← he]
    exact ((contMDiff_iff_contDiff.mp (hf.comp hc)).differentiable (by simp) t).hasDerivAt
  have hbound (t : ℝ) : ‖slope t‖ ≤ G := by
    have h := abs_apply_le_norm0S g (γ t) 1 (differential1FormFun (I := I) f (γ t))
      (fun _ => vel t)
    have hs : g.inner (γ t) (vel t) (vel t) = 1 := hu t
    rw [Fin.prod_univ_one, hs, Real.sqrt_one, mul_one] at h
    exact h.trans (hgrad (γ t))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (b := l)
    (fun t _ => (hdif t).hasDerivWithinAt) (fun t _ => hbound t) l (right_mem_Icc.mpr hl.le)
  change |f y - f p| ≤ G * (Manifold.riemannianEDist I p y).toReal
  simpa only [Function.comp_apply, h0, hend, Real.norm_eq_abs, hd, ENNReal.toReal_ofReal hl.le,
    sub_zero] using! h
-- End of abs_sub_le_gradient_bound_mul_distance

end RicciFlow.Geometry.Comparison

end

end

section

/-! # Curvature on every sufficiently high scalar-record slice -/

open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

noncomputable section

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- On a complete three-dimensional slice, choose the trial length
`Q ^ (-δ / 4)` in the geometric interpolation estimate and use contracted Bianchi. -/
theorem scalar_gradient_at_scale (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 3)
    {Q δ C B : ℝ} (hQ : 0 < Q)
    (hE : ∀ x, √(normSq0S g x 2 (field g x)) ≤ C * Q ^ (-δ / 2))
    (hH : ∀ x, √(normSq0S g x 4 (iterCov g 2 (field g) 2 x)) ≤ B) (x : M) :
    √(normSq0S g x 1 (differential1FormFun (I := I) (metricScalarAt g) x)) ≤
      18 * (2 * C + B / 2) * Q ^ (-δ / 4) := by
  let r := Q ^ (-δ / 4)
  have hr : 0 < r := Real.rpow_pos_of_pos hQ _
  have hr2 : Q ^ (-δ / 2) = r ^ 2 := by
    dsimp only [r]
    rw [← Real.rpow_two, ← Real.rpow_mul hQ.le]
    congr 1
    ring
  have hgrad := RicciFlow.TensorInterpolation.gradient_norm_le_of_complete g hg (field g) hE hH x hr
  have hdR := differential_norm_le g x
  rw [hn, Nat.cast_ofNat] at hdR hgrad
  have hfinal := hdR.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))
  change _ ≤ 18 * (2 * C + B / 2) * r
  apply hfinal.trans_eq
  rw [hr2]
  have hfrac : 2 * (C * r ^ 2) / r = 2 * C * r := by field_simp
  rw [hfrac]
  calc
    _ = 6 * (√(3 : ℝ)) ^ 2 * (2 * C * r + B * r / 2) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]; ring
-- End of scalar_gradient_at_scale

end RicciFlow.TraceFreeRicci

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Use the radius provided by the preserved Ricci cone and a small global
scalar differential. The radius and the control of scalar curvature are
consequences; neither enters as a diameter or oscillation assumption. -/
theorem scalar_error_of_marked_ricci_cone (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 3)
    (p : M) (hp : metricScalarAt g p = 1) {ε a L : ℝ} (hε : 0 < ε)
    (hL : Real.pi / √(ε / 4) < L) (hsmall : a * L ≤ 1 / 2)
    (hcone : ∀ (x : M) (v : TangentSpace I x), g.inner x v v = 1 →
      ε * metricScalarAt g x ≤ ricciTensor g x v v)
    (hgrad : ∀ x, √(normSq0S g x 1 (differential1FormFun (I := I) (metricScalarAt g) x)) ≤ a)
    (x : M) :
    riemannianEDistOf g p x ≤ ENNReal.ofReal (Real.pi / √(ε / 4)) ∧
      |metricScalarAt g x - 1| ≤ a * L := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hK : 0 < ε / 4 := by positivity
  have hLp : 0 ≤ L := (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)).trans hL.le
  have ha : 0 ≤ a := (Real.sqrt_nonneg _).trans (hgrad p)
  have hnear (y : M) (hy : riemannianEDistOf g p y ≤ ENNReal.ofReal L) :
      |metricScalarAt g y - 1| ≤ a * L := by
    have h := Geometry.Comparison.abs_sub_le_gradient_bound_mul_distance g hg (metricScalarAt g)
      (metricScalar_smooth g) hgrad p y
    rw [hp] at h
    have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rw [ENNReal.toReal_ofReal hLp] at hd
    exact h.trans (mul_le_mul_of_nonneg_left hd ha)
  have hrad := Geometry.Comparison.riemannianEDist_le_of_ricci_on_marked_ball g hg p
    (by omega) hK hL (by
      intro y hy v hv
      have h := (abs_le.mp ((hnear y hy).trans hsmall)).1
      have hr : 1 / 2 ≤ metricScalarAt g y := by linarith
      have h' := (mul_le_mul_of_nonneg_left hr hε.le).trans (hcone y v hv)
      rw [hn]
      norm_num
      linarith only [h']) x
  exact ⟨hrad, hnear x (hrad.trans (ENNReal.ofReal_le_ofReal hL.le))⟩
-- End of scalar_error_of_marked_ricci_cone

end RicciFlow.TraceFreeRicci

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

/-- Pointwise pinching on the original metric, multiplied by the square of
the scalar curvature and rescaled by the square of the record. -/
private theorem scaled_defect_bound {A H R δ C : ℝ}
    (hH : 0 < H) (hR : 0 < R) (hRH : R ≤ H) (hδ : δ < 2) (hC : 0 ≤ C)
    (hA : A / R ^ 2 ≤ C * R ^ (-δ)) :
    H⁻¹ ^ 2 * A ≤ C * H ^ (-δ) := by
  have hAR := (div_le_iff₀ (sq_pos_of_pos hR)).mp hA
  have hrewrite (s : ℝ) (hs : 0 < s) : C * s ^ (-δ) * s ^ 2 = C * s ^ (2 - δ) := by
    rw [← Real.rpow_two s, mul_assoc, ← Real.rpow_add hs]
    congr 2
    ring
  rw [hrewrite R hR] at hAR
  have h' := hAR.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hR.le hRH (by linarith : 0 ≤ 2 - δ)) hC)
  rw [← hrewrite H hH] at h'
  calc
    H⁻¹ ^ 2 * A ≤ H⁻¹ ^ 2 * (C * H ^ (-δ) * H ^ 2) := by gcongr
    _ = _ := by field_simp

omit [SigmaCompactSpace M] in
include hD in
private theorem old_time_on_terminal_slab {τ k : ℝ} (hτ : τ ∈ P.D.carrier)
    (hk : 0 < k) (hback : 2 ≤ k * τ) (s : ℝ) (hs : s ∈ Icc (-1) 0) :
    parabolicTime τ k s ∈ Icc 0 τ ∧ parabolicTime τ k s ∈ P.D.carrier := by
  have lo : -τ ≤ s / k := (le_div_iff₀ hk).mpr (by linarith [hs.1])
  have hi := div_nonpos_of_nonpos_of_nonneg hs.2 hk.le
  have ht : parabolicTime τ k s ∈ Icc 0 τ := ⟨by dsimp [parabolicTime]; linarith,
    by dsimp [parabolicTime]; linarith⟩
  refine ⟨ht, ?_⟩
  rw [hD] at hτ ⊢
  exact ⟨ht.1, ht.2.trans_lt hτ.2⟩

include hM hD hpos in
private theorem curvature_on_single_record_slab {τ k : ℝ} (hτ : τ ∈ P.D.carrier)
    (hk : 0 < k) (hback : 2 ≤ k * τ)
    (hrec : ∀ t ∈ Icc 0 τ, ∀ y : M, P.S.scalar t y ≤ k)
    (s : ℝ) (hs : s ∈ Icc (-1) 0) (x : M) :
    nablaKRm04NormSqIntrinsic (parabolicSolution P.S τ k hk hτ) 0 s x ≤ 3 := by
  let : I.Boundaryless := hM.2.2.1
  let t := parabolicTime τ k s
  let g := (parabolicSolution P.S τ k hk hτ).base.metric s
  obtain ⟨ht, ht'⟩ := old_time_on_terminal_slab hT P hD hτ hk hback s hs
  have hsc : metricScalarAt g x = k⁻¹ * P.S.scalar t x :=
    congrFun (congrFun (parabolicSolution_scalar P.S τ k hk hτ) s) x
  have hs0 : 0 ≤ metricScalarAt g x := by
    rw [hsc]
    exact mul_nonneg (inv_nonneg.mpr hk.le) (hamilton_scalar_positive hT hM g₀ hpos P hD t ht' x).le
  have hs1 : metricScalarAt g x ≤ 1 := by
    rw [hsc, ← div_eq_inv_mul, div_le_one hk]
    exact hrec t ht x
  have hτ' := hτ
  rw [hD] at hτ'
  have hRic := hamilton_ricci_nonnegative hT hM hpos P hD τ hτ'.1 hτ'.2
  have hh := DimensionThree.normSq_riemann_le_three_mul_scalar_sq_of_ricci_nonneg g x hM.2.2.2 (by
    intro v
    change 0 ≤ metricRicciAt (scaleMetric k hk (P.S.base.metric t)) x (vec2 v v)
    rw [metricRicciAt_scaleMetric]
    exact hRic t ht x v)
  change normSq0S g x 4 (metricRm04At g x) ≤ 3
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]

private theorem rescaled_interval_eq_closed_open {D : RealTimeInterval}
    (hD : D = RealTimeInterval.closedOpen 0 T hT) (τ k : ℝ) (hk : 0 < k)
    (ht : τ ∈ D.carrier) (hends : k * (0 - τ) < k * (T - τ)) :
    let D' := RealTimeInterval.closedOpen (k * (0 - τ)) (k * (T - τ)) hends
    (parabolicInterval D τ k ht).carrier = D'.carrier ∧
      (parabolicInterval D τ k ht).regular = D'.regular := by
  subst D
  exact ⟨parabolicInterval_closedOpen_carrier_eq hT hk ht,
    parabolicInterval_closedOpen_regular_eq hT hk ht⟩

include hM hD hpos in
/-- One terminal Shi constant works for every individual record. The lower
bound on height times record time leaves a full unit of backward flow. -/
theorem terminal_shi_of_single_record :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {τ k : ℝ} (hτ : τ ∈ P.D.carrier) (hk : 0 < k),
      2 ≤ k * τ → (∀ t ∈ Icc 0 τ, ∀ y : M, P.S.scalar t y ≤ k) → ∀ x : M,
      √(nablaKRm04NormSqIntrinsic (parabolicSolution P.S τ k hk hτ) 2 0 x) ≤ D := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  let : CompactSpace M := hM.1
  let K := √(3 : ℝ)
  have hK : 0 < K := Real.sqrt_pos.mpr (by norm_num)
  let D := shiCompleteGlobalBound (Module.finrank ℝ E) 2 * K * (1 / √(1/2 : ℝ) + √K)^2
  refine ⟨D, mul_nonneg (mul_nonneg (shiCompleteGlobalBound_nonneg _ _) hK.le) (sq_nonneg _), ?_⟩
  intro τ k hτ hk hback hrec x
  have ht := hτ
  rw [hD] at ht
  have hends : k * (0 - τ) < k * (T - τ) := mul_lt_mul_of_pos_left (by linarith) hk
  let D' := RealTimeInterval.closedOpen (k * (0 - τ)) (k * (T - τ)) hends
  let S := parabolicSolution P.S τ k hk hτ
  let F := S.cast D'
  have hsets := rescaled_interval_eq_closed_open hT hD τ k hk hτ hends
  have hF : IsSolutionOn F := isSolutionOn_cast (parabolicSolution_isSolutionOn P.S
    P.isSmooth.isSolution τ k hk hτ) hsets.1 hsets.2
  have hcurv (s : ℝ) (hs : s ∈ Icc (-1) 0) (y : M) :
      nablaKRm04NormSqIntrinsic F 0 s y ≤ K^2 := by
    rw [show nablaKRm04NormSqIntrinsic F 0 s y = _ from
      nablaKRm04NormSqIntrinsic_cast (D' := D') S 0 s y]
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    exact curvature_on_single_record_slab hT hM hpos P hD hτ hk hback hrec s hs y
  have hshi := shi_positive_slab_of_solution F hF (a₀ := -1) (a := -(1/2)) (b := 0)
    (K := K) (by nlinarith only [hback]) (by norm_num) (mul_pos hk (sub_pos.mpr ht.2)) hK
    (RiemannianMetricComplete.of_compact _) hcurv 2 0 (by constructor <;> norm_num) x
  rw [show nablaKRm04NormSqIntrinsic F 2 0 x = _ from
    nablaKRm04NormSqIntrinsic_cast (D' := D') S 2 0 x] at hshi
  simpa only [show -(1/2 : ℝ) - (-1) = 1/2 by norm_num] using hshi
-- End of terminal_shi_of_single_record

omit [SigmaCompactSpace M] in
include hM hD hpos in
private theorem defect_on_single_record {δ C : ℝ} (hδ : δ < 1) (hC : 0 ≤ C)
    (hpin : PinchEstimateOn (traceFreeRicciNormSq P.S.scalar (ricciNorm P.S)) P.S.scalar
      (pinchWeight P.S.scalar δ) C P.D.carrier)
    {τ k : ℝ} (hτ : τ ∈ P.D.carrier) (hk : 0 < k) (hmax : ∀ y, P.S.scalar τ y ≤ k) (x : M) :
    let g := (parabolicSolution P.S τ k hk hτ).base.metric 0
    √(normSq0S g x 2 (field g x)) ≤ √C * k ^ (-δ / 2) := by
  let S := parabolicSolution P.S τ k hk hτ
  let g := S.base.metric 0
  have hR := hamilton_scalar_positive hT hM g₀ hpos P hD τ hτ x
  let A := traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) τ x
  have hA : k⁻¹ ^ 2 * A ≤ C * k ^ (-δ) :=
    scaled_defect_bound hk hR (hmax x) (by linarith) hC (hpin τ hτ x)
  have hscale : traceFreeRicciNormSq S.scalar (ricciNorm S) 0 x = k⁻¹ ^ 2 * A := by
    simp only [S, A, traceFreeRicciNormSq, traceFreeRicciNormSqOf,
      traceFreeRicciNormSqAtOf, parabolicSolution_scalar, parabolicSolution_ricciNorm,
      parabolicTime_zero]
    ring
  have hpow : √(k ^ (-δ)) = k ^ (-δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk.le]
    congr 1
    ring
  change √(normSq0S g x 2 (field g x)) ≤ _
  rw [field_apply, DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hM.2.2.2]
  change √(traceFreeRicciNormSq S.scalar (ricciNorm S) 0 x) ≤ _
  rw [hscale]
  simpa only [Real.sqrt_mul hC, hpow] using Real.sqrt_le_sqrt hA

include hM hD hpos in
/-- The defect and the scalar differential on the same rescaled slice. The
pinching witnesses are fixed before we choose the record point or height. -/
theorem single_record_defect_and_gradient_of_pinching {δ C : ℝ} (hδ₁ : δ < 1) (hC : 0 ≤ C)
    (hpin : PinchEstimateOn (traceFreeRicciNormSq P.S.scalar (ricciNorm P.S)) P.S.scalar
      (pinchWeight P.S.scalar δ) C P.D.carrier) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {τ k : ℝ} (hτ : τ ∈ P.D.carrier) (hk : 0 < k),
      2 ≤ k * τ → (∀ t ∈ Icc 0 τ, ∀ y : M, P.S.scalar t y ≤ k) → ∀ x : M,
      let g := (parabolicSolution P.S τ k hk hτ).base.metric 0
      √(normSq0S g x 2 (field g x)) ≤ √C * k ^ (-δ / 2) ∧
        √(normSq0S g x 1 (differential1FormFun (I := I) (metricScalarAt g) x)) ≤
          G * k ^ (-δ / 4) := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨D, hD0, hshi⟩ := terminal_shi_of_single_record hT hM hpos P hD
  let B := √(3 : ℝ) * D
  let G := 18 * (2 * √C + B / 2)
  refine ⟨G, by dsimp only [G, B]; positivity, ?_⟩
  intro τ k hτ hk hback hrec x
  have ht := hτ
  rw [hD] at ht
  let S := parabolicSolution P.S τ k hk hτ
  let g := S.base.metric 0
  have hE := defect_on_single_record hT hM hpos P hD hδ₁ hC hpin hτ hk (hrec τ ⟨ht.1, le_rfl⟩)
  have hHess (y : M) : √(normSq0S g y 4 (iterCov g 2 (field g) 2 y)) ≤ B := by
    have hh := Real.sqrt_le_sqrt (normSq_hessian_le_three_curvature g hM.2.2.2 y)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    simpa only [nablaKRm04NormSqIntrinsic, nablaKRm_eq_iterCov] using! hshi hτ hk hback hrec y
  have hgrad := scalar_gradient_at_scale g (RiemannianMetricComplete.of_compact _)
    hM.2.2.2 hk hE hHess
  exact ⟨hE x, hgrad x⟩
-- End of single_record_defect_and_gradient_of_pinching

omit [SigmaCompactSpace M] in
include hM hD in
private theorem height_times_record_time {J : ℝ} :
    ∃ H₀ : ℝ, 0 < H₀ ∧ J ≤ H₀ ∧ ∀ {τ : ℝ}, τ ∈ P.D.carrier → ∀ p : M,
      H₀ ≤ P.S.scalar τ p → 2 ≤ P.S.scalar τ p * τ := by
  let : CompactSpace M := hM.1
  obtain ⟨B, hB⟩ := ScalarBoundedAboveOnSlab.of_continuousOn
    (hamilton_scalar_slab_continuous_on hT P hD (T / 2) (by linarith))
  let H₀ := max (max 1 J) (max (B + 1) (4 / T))
  have ha : max 1 J ≤ H₀ := le_max_left _ _
  have hb : max (B + 1) (4 / T) ≤ H₀ := le_max_right _ _
  refine ⟨H₀, lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ha),
    (le_max_right _ _).trans ha, ?_⟩
  intro τ hτ p hhigh
  have hτ0 : 0 ≤ τ := by rw [hD] at hτ; exact hτ.1
  have hlate : T / 2 < τ := by
    by_contra! hearly
    have h := hB τ ⟨hτ0, hearly⟩ p
    change P.S.scalar τ p ≤ B at h
    linarith only [h, (le_max_left (B + 1) (4 / T)).trans (hb.trans hhigh)]
  have hq : 4 / T ≤ P.S.scalar τ p := (le_max_right _ _).trans (hb.trans hhigh)
  have hproduct := (div_le_iff₀ hT).mp hq
  have hp : 0 ≤ P.S.scalar τ p := (div_nonneg (by norm_num) hT.le).trans hq
  nlinarith only [hproduct, mul_nonneg hp (sub_nonneg.mpr hlate.le)]

omit [SigmaCompactSpace M] in
private theorem cone_at_rescaled_time_zero [I.Boundaryless] {ε τ k : ℝ}
    (hτ : τ ∈ P.D.carrier) (hk : 0 < k)
    (hcone : PinchPres (fun t => P.S.base.metric t) (twoTensorSecToFamily P.S.ricci)
      P.S.scalar τ ε) (hτ0 : 0 ≤ τ) (x : M) (v : TangentSpace I x) :
    let g := (parabolicSolution P.S τ k hk hτ).base.metric 0
    g.inner x v v = 1 → ε * metricScalarAt g x ≤ ricciTensor g x v v := by
  dsimp only
  intro hv
  let g₁ := P.S.base.metric τ
  have hg : (parabolicSolution P.S τ k hk hτ).base.metric 0 = scaleMetric k hk g₁ := by
    simp only [g₁, parabolicSolution_metric, parabolicTime_zero]
  rw [hg, scaleMetric_inner] at hv
  rw [hg, metricScalarAt_scaleMetric, ← metricRicciAt_apply_eq_ricciTensor,
    metricRicciAt_scaleMetric]
  have hh := hcone τ ⟨hτ0, le_rfl⟩ x v
  change 0 ≤ metricRicciAt g₁ x (vec2 v v) - ε * metricScalarAt g₁ x * g₁.inner x v v at hh
  have hunit : g₁.inner x v v = k⁻¹ := by
    apply (mul_left_cancel₀ hk.ne')
    simpa only [mul_inv_cancel₀ hk.ne'] using hv
  rw [hunit] at hh
  linarith only [hh]

include hM hD hpos in
/-- Fix the exponent and coefficient in Hamilton's original pinching estimate.
One height threshold and one constant then control every later choice of a
spacetime record, every point on its slice, and every tangent two-plane. -/
theorem single_record_curvature_rate_of_pinching {δ C : ℝ} (hδ : 0 < δ)
    (hδ₁ : δ < 1) (hC : 0 ≤ C)
    (hpin : PinchEstimateOn (traceFreeRicciNormSq P.S.scalar (ricciNorm P.S)) P.S.scalar
      (pinchWeight P.S.scalar δ) C P.D.carrier) :
    ∃ A H₀ : ℝ, 0 < A ∧ 0 < H₀ ∧ ∀ τ ∈ P.D.carrier, ∀ p : M,
      (∀ t ∈ Icc 0 τ, ∀ y : M, P.S.scalar t y ≤ P.S.scalar τ p) →
      H₀ ≤ P.S.scalar τ p → ∀ x : M,
      let k := P.S.scalar τ p
      |P.S.scalar τ x / k - 1| ≤ A * k ^ (-δ / 4) ∧
        ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
          |sectionalCurvature (P.S.base.metric τ) x v w / k - 1 / 6| ≤ A * k ^ (-δ / 4) := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨ε, hε, _, hcone⟩ := hamilton_fixed_pinching hT hM hpos P hD
  obtain ⟨G, hG, hrates⟩ :=
    single_record_defect_and_gradient_of_pinching hT hM hpos P hD hδ₁ hC hpin
  let L := Real.pi / √(ε / 4) + 1
  have hL : Real.pi / √(ε / 4) < L := by dsimp only [L]; linarith
  have hLp : 0 ≤ L := (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)).trans hL.le
  have hlim : Tendsto (fun k : ℝ => G * k ^ (-δ / 4) * L) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := G)).mul
      (tendsto_rpow_neg_atTop (by linarith : 0 < δ / 4))).mul (tendsto_const_nhds (x := L))
    simpa only [neg_div, mul_zero, zero_mul] using h
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : 0 < (1/2 : ℝ)))
  obtain ⟨H₀, hH, hJH, htime⟩ := height_times_record_time hT hM P hD (J := max 1 J)
  let A := 1 + √C + G * L
  have hGL : 0 ≤ G * L := mul_nonneg hG hLp
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A, H₀, hA, hH, ?_⟩
  intro τ hτ p hrec hhigh x
  let k := P.S.scalar τ p
  have hk : 0 < k := hH.trans_le hhigh
  have hk1 : 1 ≤ k := (le_max_left _ _).trans (hJH.trans hhigh)
  have hback := htime hτ p hhigh
  have ht := hτ
  rw [hD] at ht
  let S := parabolicSolution P.S τ k hk hτ
  let g := S.base.metric 0
  let r := k ^ (-δ / 4)
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos hk _).le
  have hg : g = scaleMetric k hk (P.S.base.metric τ) := by
    simp only [g, S, parabolicSolution_metric, parabolicTime_zero]
  have hsc (y : M) : metricScalarAt g y = P.S.scalar τ y / k := by
    rw [hg, metricScalarAt_scaleMetric, div_eq_inv_mul]
    rfl
  have hp : metricScalarAt g p = 1 := by rw [hsc]; exact div_self hk.ne'
  have hbounds := hrates hτ hk hback hrec
  have hgrad (y : M) := (hbounds y).2
  have hsmall : G * r * L ≤ 1 / 2 := (hJ k ((le_max_right _ _).trans (hJH.trans hhigh))).le
  have hrad := scalar_error_of_marked_ricci_cone g (RiemannianMetricComplete.of_compact _)
    hM.2.2.2 p hp hε hL hsmall
    (cone_at_rescaled_time_zero P hτ hk (hcone τ ht.1 ht.2) ht.1) hgrad x
  have hscalar : |metricScalarAt g x - 1| ≤ G * L * r := by
    simpa only [mul_right_comm G r L] using hrad.2
  have hs' : G * L ≤ A := by dsimp only [A]; linarith [Real.sqrt_nonneg C]
  refine ⟨by rw [← hsc]; exact hscalar.trans (mul_le_mul_of_nonneg_right hs' hr), ?_⟩
  intro v w hvw
  obtain ⟨u, z, hu, hz, huz, hquot⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := DimensionThree.exists_orthonormal_three_frame_of_pair g x hM.2.2.2
    u z hu hz huz
  have hsec : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u z hu hz huz,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hquot.symm
  have hpe := DimensionThree.abs_sectionalCurvature_sub_sixth_scalar_le g x b hb
  rw [← hsec, ← field_apply] at hpe
  have hpow : k ^ (-δ / 2) ≤ r := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hnear := (hpe.trans (hbounds x).1).trans
    (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _))
  have hsecScale : sectionalCurvature g x v w =
      sectionalCurvature (P.S.base.metric τ) x v w / k := by
    rw [hg, sectionalCurvature_scaleMetric, div_eq_inv_mul]
  rw [← hsecScale]
  have hposR : 0 ≤ (G * L) * r := mul_nonneg hGL hr
  have h := abs_le.mp hscalar
  have h' := abs_le.mp hnear
  change |sectionalCurvature g x v w - 1 / 6| ≤ A * r
  apply abs_le.mpr
  dsimp only [A]
  constructor <;> nlinarith only [h.1, h.2, h'.1, h'.2, hposR, hr]
-- End of single_record_curvature_rate_of_pinching

include hM hD hpos in
/-- On high scalar records of Hamilton's actual flow, the relative scalar
error and the error on every rescaled tangent plane share a uniform power
rate. All constants are chosen before the record, the point, and the plane. -/
theorem hamilton_high_record_curvature_rates :
    ∃ δ A H₀ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < A ∧ 0 < H₀ ∧ ∀ τ ∈ P.D.carrier, ∀ p : M,
      (∀ t ∈ Icc 0 τ, ∀ y : M, P.S.scalar t y ≤ P.S.scalar τ p) →
      H₀ ≤ P.S.scalar τ p → ∀ x : M,
      let k := P.S.scalar τ p
      0 ≤ 1 - P.S.scalar τ x / k ∧ 1 - P.S.scalar τ x / k ≤ A * k ^ (-δ / 4) ∧
        ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
          |sectionalCurvature (P.S.base.metric τ) x v w / k - 1 / 6| ≤ A * k ^ (-δ / 4) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, C, hδ, hδ₁, hC, hpin⟩ := hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  obtain ⟨A, H₀, hA, hH, hrate⟩ := single_record_curvature_rate_of_pinching hT hM hpos P hD
    hδ hδ₁ hC hpin
  refine ⟨δ, A, H₀, hδ, hδ₁, hA, hH, ?_⟩
  intro τ hτ p hrec hhigh x
  have hτ₀ : 0 ≤ τ := by rw [hD] at hτ; exact hτ.1
  have hk := hH.trans_le hhigh
  have hr := hrate τ hτ p hrec hhigh x
  exact ⟨sub_nonneg.mpr ((div_le_one hk).mpr (hrec τ ⟨hτ₀, le_rfl⟩ x)),
    by linarith only [(abs_le.mp hr.1).1], hr.2⟩
-- End of hamilton_high_record_curvature_rates

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # The metric in units of the time remaining

When the remaining time falls by a factor of e, the new time advances by one.
We differentiate this actual family of smooth metrics on the fixed manifold.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

/-- The amount of original time left when the logarithmic clock reads σ. -/
def remainingDuration (b σ : ℝ) : ℝ := b * Real.exp (-σ)

theorem remainingDuration_pos {b : ℝ} (hb : 0 < b) (σ : ℝ) : 0 < remainingDuration b σ :=
  mul_pos hb (Real.exp_pos _)

private theorem duration_derivative (b σ : ℝ) :
    HasDerivAt (remainingDuration b) (-remainingDuration b σ) σ := by
  change HasDerivAt (fun y : ℝ => b * Real.exp (-y)) _ σ
  convert ((hasDerivAt_id σ).neg.exp.const_mul b) using 1 <;> simp [remainingDuration]

/-- The observation time in the original flow. -/
def logObservationTime (T b σ : ℝ) : ℝ := T - remainingDuration b σ

theorem logObservationTime_hasDerivAt (T b σ : ℝ) :
    HasDerivAt (logObservationTime T b) (remainingDuration b σ) σ := by
  change HasDerivAt (fun y : ℝ => T - remainingDuration b y) _ σ
  simpa only [neg_neg] using (duration_derivative b σ).const_sub T

/-- The original fixed-manifold metric divided by the remaining time. -/
def remainingTimeMetric (S : SolutionOn (I := I) (M := M) D) (T b : ℝ)
    (hb : 0 < b) (σ : ℝ) : SmoothRiemannianMetric I M :=
  scaleMetric (remainingDuration b σ)⁻¹ (inv_pos.mpr (remainingDuration_pos hb σ))
    (S.base.metric (logObservationTime T b σ))

/-- The covariant two-tensor giving the metric speed in the logarithmic clock. -/
def remainingTimeMetricSpeed (g : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  Tensor0SBundle.metricTensorField g - (2 : ℝ) • metricRicci g

/-- The logarithmic speed tensor evaluated on a fixed pair of tangent vectors. -/
theorem remainingTimeMetricSpeed_apply (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    remainingTimeMetricSpeed g x (vec2 v w) =
      g.inner x v w - 2 * metricRicciAt g x (vec2 v w) := by
  change (Tensor0SBundle.metricTensorField g x) (vec2 v w) -
    2 * metricRicciAt g x (vec2 v w) = _
  rw [Tensor0SBundle.metricTensorField_apply]
  simp [vec2]

/-- The squared norm of the logarithmic speed splits into its scalar and
trace-free parts in dimension three. -/
theorem remainingTimeMetricSpeed_norm_sq (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    Tensor0SBundle.normSq0S g x 2 (remainingTimeMetricSpeed g x) =
      4 * (Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 / 3) +
        4 / 3 * (metricScalarAt g x - 3 / 2) ^ 2 := by
  have hdim' : Module.finrank ℝ E = 3 := hdim
  have hval : remainingTimeMetricSpeed g x = (-2 : ℝ) •
      (metricRicciAt g x - (1 / 2 : ℝ) • Geometry.Operator.metricTensor0S g x) := by
    change Tensor0SBundle.metricTensorField g x - (2 : ℝ) • metricRicciAt g x = _
    change Geometry.Operator.metricTensor0S g x - (2 : ℝ) • metricRicciAt g x = _
    module
  rw [hval, Tensor0SBundle.normSq0S_smul,
    Tensor0SBundle.normSq0S_sub_smul_metricTensor0S, hdim', ← metricScalarAt_def]
  push_cast
  ring
-- End of remainingTimeMetricSpeed_norm_sq

/-- The same identity written entirely with data at the original scale. -/
theorem remainingTimeMetricSpeed_norm_sq_original (g : SmoothRiemannianMetric I M)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) {u : ℝ} (hu : 0 < u) :
    let G := scaleMetric u⁻¹ (inv_pos.mpr hu) g
    Tensor0SBundle.normSq0S G x 2 (remainingTimeMetricSpeed G x) =
      4 * u ^ 2 * (Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) -
        (metricScalarAt g x) ^ 2 / 3) + 4 / 3 * (u * metricScalarAt g x - 3 / 2) ^ 2 := by
  dsimp only
  rw [remainingTimeMetricSpeed_norm_sq _ x hdim, metricScalarAt_scaleMetric,
    metricRicciAt_scaleMetric, Tensor0SBundle.normSq0S_scale, inv_inv]
  ring
-- End of remainingTimeMetricSpeed_norm_sq_original

/-- The logarithmic metric speed on any fixed tangent vectors equals the metric
itself minus twice the covariant Ricci tensor of the original flow. -/
theorem remainingTimeMetric_hasDerivAt (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T b σ : ℝ} (hb : 0 < b)
    (ht : logObservationTime T b σ ∈ D.regular) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (S.remainingTimeMetric T b hb s).inner x v w)
      ((S.remainingTimeMetric T b hb σ).inner x v w -
        2 * S.ricciAt (logObservationTime T b σ) x (vec2 v w)) σ := by
  let q := logObservationTime T b σ
  let u := remainingDuration b σ
  have hu : u ≠ 0 := (remainingDuration_pos hb σ).ne'
  have hflow : HasDerivAt (fun r => (S.base.metric r).inner x v w)
      (-2 * S.ricciAt q x (vec2 v w)) q :=
    (hS.equation ⟨q, ht⟩ x v w).hasDerivAt (D.regular_mem_nhds ht)
  have hscale := (duration_derivative b σ).inv hu
  have heval := hflow.comp σ (logObservationTime_hasDerivAt T b σ)
  convert hscale.mul heval using 1
  · funext s
    rfl
  change u⁻¹ * (S.base.metric q).inner x v w - 2 * S.ricciAt q x (vec2 v w) = _
  change _ = -(-u) / u ^ 2 * (S.base.metric q).inner x v w +
    u⁻¹ * (-2 * S.ricciAt q x (vec2 v w) * u)
  field_simp [hu]
  ring
-- End of remainingTimeMetric_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.SolutionOn

end

end

section

/-! # Positive metric limits from integrable relative speed

Evaluate the metric velocity on fixed tangent vectors. Integrating its diagonal
estimate first compares every time with the initial metric. Integrating again,
now on arbitrary pairs in the initial units, controls the change after any time
by the remaining integral of the speed.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Set Filter MeasureTheory DifferentialGeometry
open scoped _root_.Topology _root_.Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A bound for the actual time derivative of the metric on two fixed vectors.
The norms on the right are those of the evolving metric. -/
def HasRelativeMetricSpeedBound (g : ℝ → SmoothRiemannianMetric I M) (a : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x), ∃ d : ℝ,
    HasDerivWithinAt (fun r => (g r).inner x v w) d (Ici 0) t ∧
      |d| ≤ a t * Real.sqrt ((g t).inner x v v) * Real.sqrt ((g t).inner x w w)

private theorem norm_sub_le_speed_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hder : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt f d (Ici 0) u ∧ ‖d‖ ≤ a u) :
    ‖f t - f s‖ ≤ ∫ u in s..t, a u := by
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hst
  · intro u hu
    obtain ⟨d, hd, _⟩ := hder u hu
    exact hd.continuousWithinAt.mono (fun v hv => hs.trans hv.1)
  · intro u hu
    obtain ⟨d, hd, _⟩ := hder u ⟨hu.1.le, hu.2.le⟩
    exact hd.differentiableWithinAt.mono (fun v hv => hs.trans hv.1.le)
  · exact Filter.Eventually.of_forall (fun u hu => by
      obtain ⟨d, hd, h⟩ := hder u ⟨hu.1.le, hu.2.le⟩
      rw [(hd.hasDerivAt (Ici_mem_nhds (hs.trans_lt hu.1))).deriv]
      exact h)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (ha.mono_set (fun u hu => hs.trans_lt hu.1))

private theorem abs_sub_le_speed_integral {f a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hder : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt f d (Ici 0) u ∧ |d| ≤ a u) :
    |f t - f s| ≤ ∫ u in s..t, a u :=
  norm_sub_le_speed_integral ha hs hst hder

/-- The zero-order speed integral bounds every squared length from below and above,
uniformly in time, point and vector. -/
theorem HasRelativeMetricSpeedBound.metric_equivalence
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace I x) :
    Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ (g t).inner x v v ∧
      (g t).inner x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  let f (r : ℝ) := (g r).inner x v v
  have hp (r) : 0 < f r := (g r).pos x v hv
  have hlog := abs_sub_le_speed_integral (f := fun r => Real.log (f r)) hi le_rfl ht (by
    intro r hr
    obtain ⟨d, hd, hb⟩ := h r hr.1 x v v
    refine ⟨d / f r, hd.log (hp r).ne', ?_⟩
    rw [abs_div, abs_of_pos (hp r), div_le_iff₀ (hp r)]
    simpa only [mul_assoc, Real.mul_self_sqrt (hp r).le, f] using hb)
  have htail := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))
  have hnonneg : 0 ≤ ∫ u in Ioi t, a u :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => ha u (ht.trans hu.le))
  have hcmp : |Real.log (f t) - Real.log (f 0)| ≤ ∫ u in Ioi 0, a u :=
    hlog.trans (by linarith)
  rw [abs_le] at hcmp
  constructor
  · calc
      Real.exp (-(∫ u in Ioi 0, a u)) * (f 0) =
          Real.exp (-(∫ u in Ioi 0, a u) + Real.log (f 0)) := by
            rw [Real.exp_add, Real.exp_log (hp 0)]
      _ ≤ Real.exp (Real.log (f t)) := Real.exp_le_exp.mpr (by linarith [hcmp.1])
      _ = f t := Real.exp_log (hp t)
  · calc
      f t = Real.exp (Real.log (f t)) := (Real.exp_log (hp t)).symm
      _ ≤ Real.exp ((∫ u in Ioi 0, a u) + Real.log (f 0)) :=
        Real.exp_le_exp.mpr (by linarith [hcmp.2])
      _ = _ := by rw [Real.exp_add, Real.exp_log (hp 0)]
-- End of HasRelativeMetricSpeedBound.metric_equivalence

private theorem sqrt_le_of_le_mul {A B C : ℝ} (hA : 0 ≤ A) (h : B ≤ A * C) :
    Real.sqrt B ≤ Real.sqrt A * Real.sqrt C := by
  rw [← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt h

/-- After comparison with the initial metric, the tail of the same scalar
speed envelope controls the change on every fixed pair of vectors. -/
theorem HasRelativeMetricSpeedBound.evaluation_tail
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : M) (v w : TangentSpace I x) :
    |(g t).inner x v w - (g s).inner x v w| ≤
      Real.exp (∫ u in Ioi 0, a u) * (∫ u in Ioi s, a u) *
        Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w) := by
  let K := Real.exp (∫ u in Ioi 0, a u)
  let V := Real.sqrt ((g 0).inner x v v)
  let W := Real.sqrt ((g 0).inner x w w)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hspeed (u : ℝ) (hu : 0 ≤ u) :
      ∃ d, HasDerivWithinAt (fun r => (g r).inner x v w) d (Ici 0) u ∧
          |d| ≤ (K * V * W) * a u := by
    obtain ⟨d, hd, hb⟩ := h u hu x v w
    refine ⟨d, hd, hb.trans ?_⟩
    have hv := sqrt_le_of_le_mul hK (h.metric_equivalence hi ha hu x v).2
    have hw := sqrt_le_of_le_mul hK (h.metric_equivalence hi ha hu x w).2
    calc
      _ ≤ a u * (Real.sqrt K * V) * (Real.sqrt K * W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv (ha u hu)) hw
          (Real.sqrt_nonneg _) (mul_nonneg (ha u hu) (mul_nonneg (Real.sqrt_nonneg _) hV))
      _ = a u * (Real.sqrt K * Real.sqrt K) * V * W := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]; ring
  have hd := abs_sub_le_speed_integral (f := fun r => (g r).inner x v w)
    (hi.const_mul (K * V * W)) hs hst (fun u hu => hspeed u (hs.trans hu.1))
  rw [intervalIntegral.integral_const_mul] at hd
  have he := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hs))
    (hi.mono_set (Ioi_subset_Ioi (hs.trans hst)))
  have hn : 0 ≤ ∫ u in Ioi t, a u :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => ha u ((hs.trans hst).trans hu.le))
  calc
    _ ≤ (K * V * W) * (∫ u in Ioi s, a u) :=
      hd.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hK hV) hW))
    _ = _ := by dsimp [K, V, W]; ring
-- End of HasRelativeMetricSpeedBound.evaluation_tail

private theorem opNorm_le_of_relative_evaluation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (B A : V →L[ℝ] V →L[ℝ] ℝ) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ v w : V, |B v w| ≤ k * Real.sqrt (A v v) * Real.sqrt (A w w)) :
    ‖B‖ ≤ k * ‖A‖ := by
  have hs (v : V) : Real.sqrt (A v v) ≤ Real.sqrt ‖A‖ * ‖v‖ := by
    have he := (le_abs_self (A v v)).trans (A.le_opNorm₂ v v)
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (norm_nonneg A)]
    exact Real.sqrt_le_sqrt (by nlinarith only [he])
  apply B.opNorm_le_bound₂ (mul_nonneg hk (norm_nonneg A))
  intro v w
  calc
    ‖B v w‖ ≤ k * Real.sqrt (A v v) * Real.sqrt (A w w) := h v w
    _ ≤ k * (Real.sqrt ‖A‖ * ‖v‖) * (Real.sqrt ‖A‖ * ‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hs v) hk) (hs w) (Real.sqrt_nonneg _)
        (mul_nonneg hk (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)))
    _ = k * (Real.sqrt ‖A‖ * Real.sqrt ‖A‖) * ‖v‖ * ‖w‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt (norm_nonneg A)]

private theorem exists_limit_from_tail {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (F : ℝ → V) (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ s ≥ 0, ∀ t ≥ s, ‖F t - F s‖ ≤ e s) : ∃ L, Tendsto F atTop (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine _root_.Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
    (he.eventually_lt_const hε))
  refine ⟨F '' Ici N, image_mem_map (Ici_mem_atTop N), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rcases le_total s t with hst | hts
  · rw [dist_comm, dist_eq_norm]
    exact (h s (hN s hs).1 t hst).trans_lt (hN s hs).2
  · rw [dist_eq_norm]
    exact (h t (hN t ht).1 s hts).trans_lt (hN t ht).2

private local instance fiberAddGroup (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance fiberNormedSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance modelDualNormedAdd : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance modelDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance modelBilinNormedAdd : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance modelBilinNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance fiberDualNormedAdd (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
private local instance fiberDualNormedSpace (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
private local instance fiberBilinNormedAdd (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
private local instance fiberBilinNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))

variable [FiniteDimensional ℝ E]

private local instance modelBilinComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] ℝ) :=
  FiniteDimensional.complete ℝ _
private local instance fiberBilinComplete (x : M) :
    CompleteSpace (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (CompleteSpace (E →L[ℝ] E →L[ℝ] ℝ))

private theorem limit_inner {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) (x : M) :
    ∃ L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      Tendsto (fun t => (g t).inner x) atTop (𝓝 L) := by
  let K := Real.exp (∫ u in Ioi 0, a u)
  have htail : Tendsto (fun s : ℝ => ∫ u in Ioi s, a u) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  apply exists_limit_from_tail (fun t => (g t).inner x)
    (fun s => (K * (∫ u in Ioi s, a u)) * ‖(g 0).inner x‖)
  · simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := K)).mul htail).mul_const ‖(g 0).inner x‖
  · intro s hs t hst
    apply opNorm_le_of_relative_evaluation _ ((g 0).inner x)
      (mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi
        (fun u hu => ha u (hs.trans hu.le))))
    intro v w
    exact h.evaluation_tail hi ha hs hst x v w

omit [FiniteDimensional ℝ E] in
private theorem limit_section_continuous
    (g : ℝ → SmoothRiemannianMetric I M)
    (L : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (θ : ℝ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hn : ∀ t ≥ 0, 0 ≤ θ t)
    (herr : ∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x),
      |L x v w - (g t).inner x v w| ≤ θ t * Real.sqrt ((g 0).inner x v v) *
        Real.sqrt ((g 0).inner x w w)) :
    Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (L x)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [FiberBundle.continuousAt_section]
  let φ := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p
  let τ := trivializationAt E (TangentSpace I) p
  let F (t : ℝ) (y : M) := (φ ⟨y, (g t).inner y⟩).2
  let G (y : M) := (φ ⟨y, L y⟩).2
  have hφ : p ∈ φ.baseSet := mem_baseSet_trivializationAt _ _ _
  have hτ : p ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ _
  have hc (t : ℝ) : ContinuousOn (F t) φ.baseSet := by
    apply ContinuousOn.snd
    apply φ.continuousOn.comp (g t).contMDiff.continuous.continuousOn
    exact fun y hy => φ.mem_source.mpr hy
  let C := ‖F 0 p‖ + 1
  have hC : ‖F 0 p‖ < C := by dsimp only [C]; linarith
  let U := φ.baseSet ∩ τ.baseSet ∩ {y | ‖F 0 y‖ < C}
  have hU : U ∈ 𝓝 p := inter_mem (inter_mem (φ.open_baseSet.mem_nhds hφ)
    (τ.open_baseSet.mem_nhds hτ)) (((hc 0).continuousAt (φ.open_baseSet.mem_nhds hφ)).norm
      |>.eventually_lt continuousAt_const hC)
  have hconv : TendstoUniformlyOn F G atTop U := by
    apply _root_.Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hsmall : Tendsto (fun t => θ t * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using hθ.mul_const C
    filter_upwards [eventually_ge_atTop (0 : ℝ), hsmall.eventually_lt_const hε] with t ht hsmall'
    intro y hy
    have hbound : ‖G y - F t y‖ ≤ θ t * ‖F 0 y‖ := by
      apply opNorm_le_of_relative_evaluation _ (F 0 y) (hn t ht)
      intro v w
      change |G y v w - F t y v w| ≤ _
      simpa only [F, G, φ, BilinearForm.trivializationAt_apply p hy.1.2] using
        herr t ht y (τ.symmL ℝ y v) (τ.symmL ℝ y w)
    rw [dist_eq_norm]
    exact hbound.trans_lt ((mul_le_mul_of_nonneg_left hy.2.le (hn t ht)).trans_lt hsmall')
  exact (hconv.continuousOn (Filter.Eventually.frequently <| Filter.Eventually.of_forall
    (fun t => (hc t).mono (fun _ hy => hy.1.1)))).continuousAt hU

/-- Construct the limiting metric on the same tangent bundle. Its squared lengths
obey the same two-sided comparison with the initial metric. On initial unit
vectors the convergence is uniform over every point of the manifold. -/
theorem HasRelativeMetricSpeedBound.exists_continuous_metric_limit
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) :
    ∃ L : Bundle.ContinuousRiemannianMetric E (TangentSpace I),
      (∀ (x : M) (v : TangentSpace I x),
        Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ L.inner x v v ∧
          L.inner x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v) ∧
      (∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x),
        |(g t).inner x v w - L.inner x v w| ≤
          Real.exp (∫ u in Ioi 0, a u) * (∫ u in Ioi t, a u) *
            Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w)) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v w : TangentSpace I x),
        (g 0).inner x v v ≤ 1 → (g 0).inner x w w ≤ 1 →
          |(g t).inner x v w - L.inner x v w| < ε) := by
  choose L hlim using limit_inner h hi ha
  have hev (x : M) (v w : TangentSpace I x) :
      Tendsto (fun t => (g t).inner x v w) atTop (𝓝 (L x v w)) :=
    (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      ((ContinuousLinearMap.apply ℝ (TangentSpace I x →L[ℝ] ℝ) v).continuous.tendsto _)).comp
      (hlim x)
  let θ (t : ℝ) := Real.exp (∫ u in Ioi 0, a u) * (∫ u in Ioi t, a u)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have htail : Tendsto (fun t : ℝ => ∫ u in Ioi t, a u) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    simpa only [θ, mul_zero] using
      (tendsto_const_nhds (x := Real.exp (∫ u in Ioi 0, a u))).mul htail
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ θ t :=
    mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi
      (fun u hu => ha u (ht.trans hu.le)))
  have heqv (x : M) (v : TangentSpace I x) :
      Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ L x v v ∧
      L x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v := by
    constructor
    · exact ge_of_tendsto (hev x v v) ((eventually_ge_atTop (0 : ℝ)).mono
        (fun _ ht => (h.metric_equivalence hi ha ht x v).1))
    · exact le_of_tendsto (hev x v v) ((eventually_ge_atTop (0 : ℝ)).mono
        (fun _ ht => (h.metric_equivalence hi ha ht x v).2))
  have herr (s : ℝ) (hs : 0 ≤ s) (x : M) (v w : TangentSpace I x) :
      |L x v w - (g s).inner x v w| ≤ θ s * Real.sqrt ((g 0).inner x v v) *
        Real.sqrt ((g 0).inner x w w) := by
    apply le_of_tendsto (((hev x v w).sub_const ((g s).inner x v w)).abs)
    exact (eventually_ge_atTop s).mono (fun _ hst => h.evaluation_tail hi ha hs hst x v w)
  have hp (x : M) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < L x v v :=
    (mul_pos (Real.exp_pos _) ((g 0).pos x v hv)).trans_le (heqv x v).1
  let gLimit : Bundle.ContinuousRiemannianMetric E (TangentSpace I) :=
    { inner := L
      symm := fun x v w => tendsto_nhds_unique (hev x v w)
        ((hev x w v).congr (fun t => (g t).symm x w v))
      pos := hp
      isVonNBounded := fun x => DifferentialGeometry.Geometry.posDef_isVonNBounded
        (E := E) (L x) (hp x)
      continuous := limit_section_continuous g L θ hθ hn herr }
  refine ⟨gLimit, heqv, fun t ht x v w => ?_, fun ε hε => ?_⟩
  · rw [abs_sub_comm]
    exact herr t ht x v w
  · filter_upwards [hθ.eventually_lt_const hε, eventually_ge_atTop (0 : ℝ)] with t he ht
    intro x v w hv hw
    rw [abs_sub_comm]
    calc
      _ ≤ θ t * Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w) := herr t ht x v w
      _ ≤ θ t * 1 * 1 := by
        apply mul_le_mul _ (Real.sqrt_le_one.mpr hw) (Real.sqrt_nonneg _) (by simpa using hn t ht)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hv) (hn t ht)
      _ < ε := by simpa using he
-- End of HasRelativeMetricSpeedBound.exists_continuous_metric_limit

/-- An exponentially decaying relative speed gives a continuous limiting metric
on the fixed manifold, with an exponential bound for its distance on every pair. -/
theorem HasRelativeMetricSpeedBound.exists_limit_of_exponential
    {g : ℝ → SmoothRiemannianMetric I M} {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k)
    (h : HasRelativeMetricSpeedBound g (fun t => C * Real.exp (-k * t))) :
    ∃ L : Bundle.ContinuousRiemannianMetric E (TangentSpace I),
      (∀ (x : M) (v : TangentSpace I x),
        Real.exp (-(C / k)) * (g 0).inner x v v ≤ L.inner x v v ∧
          L.inner x v v ≤ Real.exp (C / k) * (g 0).inner x v v) ∧
      (∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x),
        |(g t).inner x v w - L.inner x v w| ≤
          Real.exp (C / k) * (C / k * Real.exp (-k * t)) *
            Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w)) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0).const_mul C
  obtain ⟨L, he, ht, _⟩ := h.exists_continuous_metric_limit hi
    (fun t _ => mul_nonneg hC (Real.exp_pos _).le)
  have hint (t : ℝ) : (∫ u in Ioi t, C * Real.exp (-k * u)) = C / k * Real.exp (-k * t) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hk)]
    ring
  have h0 : (∫ u in Ioi 0, C * Real.exp (-k * u)) = C / k := by simpa using hint 0
  exact ⟨L, by simpa only [h0] using he, by simpa only [h0, hint] using ht⟩
-- End of HasRelativeMetricSpeedBound.exists_limit_of_exponential

section Chart

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Integrating a uniform bound on the genuine time derivative constructs the
uniform limit of a coordinate quantity and bounds its error by the tail integral. -/
theorem exists_uniform_limit_of_integrable_speed {U : Set X} (F : ℝ → X → V) (b : ℝ → ℝ)
    (hi : IntegrableOn b (Ioi 0)) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hd : ∀ t ≥ 0, ∀ x ∈ U, ∃ d,
      HasDerivWithinAt (fun r => F r x) d (Ici 0) t ∧ ‖d‖ ≤ b t) :
    ∃ L : X → V, TendstoUniformlyOn F L atTop U ∧
      ∀ t ≥ 0, ∀ x ∈ U, ‖F t x - L x‖ ≤ ∫ r in Ioi t, b r := by
  have htail : Tendsto (fun s : ℝ => ∫ r in Ioi s, b r) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hinc (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (hst : s ≤ t) (x : X) (hx : x ∈ U) :
      ‖F t x - F s x‖ ≤ ∫ r in Ioi s, b r := by
    apply (norm_sub_le_speed_integral hi hs hst (fun r hr => hd r (hs.trans hr.1) x hx)).trans
    have hsum := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hs))
      (hi.mono_set (Ioi_subset_Ioi (hs.trans hst)))
    have hnonneg : 0 ≤ ∫ r in Ioi t, b r := setIntegral_nonneg measurableSet_Ioi
      (fun r hr => hb r ((hs.trans hst).trans hr.le))
    linarith
  have hlim (x : X) : ∃ l, x ∈ U → Tendsto (fun t => F t x) atTop (𝓝 l) := by
    by_cases hx : x ∈ U
    · obtain ⟨l, hl⟩ := exists_limit_from_tail (fun t => F t x) _ htail
        (fun s hs t hst => hinc s hs t hst x hx)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose L hL using hlim
  have herr (t : ℝ) (ht : 0 ≤ t) (x : X) (hx : x ∈ U) :
      ‖F t x - L x‖ ≤ ∫ r in Ioi t, b r := by
    rw [norm_sub_rev]
    apply le_of_tendsto (((hL x hx).sub_const (F t x)).norm)
    exact (eventually_ge_atTop t).mono (fun s hs => hinc t ht s hs x hx)
  refine ⟨L, _root_.Metric.tendstoUniformlyOn_iff.mpr ?_, herr⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), htail.eventually_lt_const hε] with t ht he
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact (herr t ht x hx).trans_lt he
-- End of exists_uniform_limit_of_integrable_speed

omit [FiniteDimensional ℝ E] in
/-- On an open chart, suppose that every spatial derivative of the coefficient
family has an integrable envelope for its time derivative. There is one smooth
limiting coefficient. Every spatial derivative is its actual derivative, and
its uniform error is bounded by that order's own remaining speed integral. -/
theorem exists_smooth_limit_of_chart_speeds {U : Set E} (hU : IsOpen U) (F : ℝ → E → V)
    (hF : ∀ t ≥ 0, ContDiffOn ℝ ∞ (F t) U) (b : ℕ → ℝ → ℝ)
    (hi : ∀ m, IntegrableOn (b m) (Ioi 0)) (hb : ∀ m t, 0 ≤ t → 0 ≤ b m t)
    (hd : ∀ m t, 0 ≤ t → ∀ x ∈ U, ∃ d,
      HasDerivWithinAt (fun r => iteratedFDeriv ℝ m (F r) x) d (Ici 0) t ∧ ‖d‖ ≤ b m t) :
    ∃ f : E → V, ContDiffOn ℝ ∞ f U ∧
      ∀ m, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (F t)) (iteratedFDeriv ℝ m f)
        atTop U ∧ ∀ t ≥ 0, ∀ x ∈ U,
          ‖iteratedFDeriv ℝ m (F t) x - iteratedFDeriv ℝ m f x‖ ≤ ∫ r in Ioi t, b m r := by
  choose L hconv htail using fun m =>
    exists_uniform_limit_of_integrable_speed (U := U) (fun t => iteratedFDeriv ℝ m (F t))
      (b m) (hi m) (hb m) (hd m)
  let c (m : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V
  have hD (m : ℕ) (x : E) (hx : x ∈ U) : HasFDerivAt (L m) (c m (L (m + 1) x)) x := by
    have hsp (t : ℝ) (ht : 0 ≤ t) (y : E) (hy : y ∈ U) : HasFDerivAt (iteratedFDeriv ℝ m (F t))
        (c m (iteratedFDeriv ℝ (m + 1) (F t) y)) y :=
      (((hF t ht).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt
    have hc := (c m).isometry.uniformContinuous.comp_tendstoUniformlyOn (hconv (m + 1))
    apply hasFDerivAt_of_tendstoUniformlyOnFilter
      (hc.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (hU.mem_nhds hx)))
      (eventually_of_mem (prod_mem_prod (Ici_mem_atTop (0 : ℝ)) (hU.mem_nhds hx))
        (fun ⟨t, y⟩ hy => hsp t hy.1 y hy.2)) (eventually_of_mem (hU.mem_nhds hx)
        (fun y hy => (hconv m).tendsto_at hy))
  let f := (continuousMultilinearCurryFin0 ℝ E V) ∘ L 0
  have heq (m : ℕ) : EqOn (L m) (iteratedFDeriv ℝ m f) U := by
    induction m with
    | zero =>
      intro x _
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ E V).symm_apply_apply _).symm
    | succ m ih =>
      intro x hx
      have hloc : iteratedFDeriv ℝ m f =ᶠ[𝓝 x] L m := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (ih hy).symm
      have hder := (hD m x hx).congr_of_eventuallyEq hloc
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hder.fderiv]
      exact ((c m).symm_apply_apply _).symm
  have hdiff (m : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m f U) U := by
    apply DifferentiableOn.congr (fun x hx => (hD m x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [iteratedFDerivWithin_of_isOpen m hU hx]
    exact (heq m hx).symm
  refine ⟨f, (contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).mpr
    ⟨fun m _ => (hdiff m).continuousOn, fun m _ => hdiff m⟩, fun m => ?_⟩
  refine ⟨(hconv m).congr_right (heq m), fun t ht x hx => ?_⟩
  rw [← heq m hx]
  exact htail m t ht x hx
-- End of exists_smooth_limit_of_chart_speeds


end Chart

/-- The bilinear form in the fixed tangent trivialization over a coordinate chart. -/
def metricChartCoefficients (p : M)
    (G : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let x := (extChartAt I p).symm z
  ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p) ⟨x, G x⟩).2

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_metricChartCoefficients (g : SmoothRiemannianMetric I M) (p : M)
    {U : Set E} (hU : U ⊆ (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (metricChartCoefficients p g.inner) U := by
  let φ := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p
  have hs := (φ.contMDiffOn_section_baseSet_iff (IB := I) (n := ∞) (s := g.inner)).mp
    g.contMDiff.contMDiffOn
  apply ContMDiffOn.contDiffOn
  apply hs.comp ((contMDiffOn_extChartAt_symm p).mono hU)
  intro z hz
  have ht : (extChartAt I p).symm z ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I p).map_target (hU hz)
  change (extChartAt I p).symm z ∈ φ.baseSet
  dsimp only [φ]
  rw [hom_trivializationAt (RingHom.id ℝ) p, Bundle.Trivialization.baseSet_continuousLinearMap]
  refine ⟨ht, ?_⟩
  rw [hom_trivializationAt (RingHom.id ℝ) p, Bundle.Trivialization.baseSet_continuousLinearMap]
  exact ⟨ht, Set.mem_univ _⟩

/-- Integrable relative metric speed and integrable speeds for every spatial
derivative in fixed charts yield one smooth positive metric on the same manifold.
The input charts are open neighborhoods in the model space, as on a manifold
without boundary. The coefficient of the limiting metric itself realizes every
chart limit, including the quantitative remainder at each order. -/
theorem HasRelativeMetricSpeedBound.exists_smooth_metric_limit
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) (U : M → Set E) (hU : ∀ p, IsOpen (U p))
    (hcenter : ∀ p, extChartAt I p p ∈ U p)
    (hdom : ∀ p, U p ⊆ (extChartAt I p).target) (b : M → ℕ → ℝ → ℝ)
    (hbi : ∀ p m, IntegrableOn (b p m) (Ioi 0)) (hbn : ∀ p m t, 0 ≤ t → 0 ≤ b p m t)
    (hbd : ∀ p m t, 0 ≤ t → ∀ z ∈ U p, ∃ d,
      HasDerivWithinAt (fun r => iteratedFDeriv ℝ m (metricChartCoefficients p (g r).inner) z)
        d (Ici 0) t ∧ ‖d‖ ≤ b p m t) :
    ∃ G : SmoothRiemannianMetric I M,
      (∀ (x : M) (v : TangentSpace I x),
        Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ G.inner x v v ∧
          G.inner x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v) ∧
      ∀ p m, TendstoUniformlyOn
        (fun t => iteratedFDeriv ℝ m (metricChartCoefficients p (g t).inner))
        (iteratedFDeriv ℝ m (metricChartCoefficients p G.inner)) atTop (U p) ∧
        ∀ t ≥ 0, ∀ z ∈ U p, ‖iteratedFDeriv ℝ m (metricChartCoefficients p (g t).inner) z -
          iteratedFDeriv ℝ m (metricChartCoefficients p G.inner) z‖ ≤ ∫ r in Ioi t, b p m r := by
  obtain ⟨L, he, herr, _⟩ := h.exists_continuous_metric_limit hi ha
  choose F hs hconv using fun p => exists_smooth_limit_of_chart_speeds (hU p)
    (fun t => metricChartCoefficients p (g t).inner)
    (fun t _ => contDiffOn_metricChartCoefficients (g t) p (hdom p))
    (b p) (hbi p) (hbn p) (hbd p)
  have hscalar (x : M) (v w : TangentSpace I x) :
      Tendsto (fun t => (g t).inner x v w) atTop (𝓝 (L.inner x v w)) := by
    let K := Real.exp (∫ u in Ioi 0, a u)
    have htail : Tendsto (fun s : ℝ => ∫ u in Ioi s, a u) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    have ht := (((tendsto_const_nhds (x := K)).mul htail).mul_const
      (Real.sqrt ((g 0).inner x v v))).mul_const (Real.sqrt ((g 0).inner x w w))
    rw [_root_.Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), ht.eventually_lt_const (by simpa using hε)]
      with t h0 ht'
    rw [Real.dist_eq]
    exact (herr t h0 x v w).trans_lt ht'
  have hsame (p : M) : EqOn (F p) (metricChartCoefficients p L.inner) (U p) := by
    intro z hz
    let x := (extChartAt I p).symm z
    let τ := trivializationAt E (TangentSpace I) p
    have hx : x ∈ τ.baseSet := by
      simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I p).map_target (hdom p hz)
    have hc := ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] E →L[ℝ] ℝ)).continuous.tendsto
      _).comp (((hconv p 0).1).tendsto_at hz)
    have hc' : Tendsto (fun t => metricChartCoefficients p (g t).inner z) atTop (𝓝 (F p z)) := by
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply, Function.comp_def] using hc
    ext v w
    have heval := (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _)).comp hc'
    apply tendsto_nhds_unique heval
    change Tendsto (fun t => metricChartCoefficients p (g t).inner z v w) atTop
      (𝓝 (metricChartCoefficients p L.inner z v w))
    simpa only [metricChartCoefficients, x, τ, BilinearForm.trivializationAt_apply p hx] using
      hscalar x (τ.symmL ℝ x v) (τ.symmL ℝ x w)
  have hreg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (L.inner x)) := by
    intro p
    rw [contMDiffAt_section]
    have hcomp := ((hs p).contDiffAt ((hU p).mem_nhds (hcenter p))).contMDiffAt.comp p
      (contMDiffAt_extChartAt (I := I) (x := p))
    apply (Filter.EventuallyEq.contMDiffAt_iff (f := (F p) ∘ extChartAt I p) ?_).mpr hcomp
    filter_upwards [(chartAt H p).open_source.mem_nhds (mem_chart_source H p),
      ((contMDiffAt_extChartAt (I := I) (x := p) (n := ∞)).continuousAt
        ((hU p).mem_nhds (hcenter p)))] with y hy hz
    rw [Function.comp_apply, hsame p hz]
    have hy' : y ∈ (extChartAt I p).source := by rwa [extChartAt_source]
    exact congrArg (fun q : M => ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p) ⟨q, L.inner q⟩).2)
      ((extChartAt I p).left_inv hy').symm
  let G : SmoothRiemannianMetric I M := { L with contMDiff := hreg }
  refine ⟨G, he, fun p m => ?_⟩
  have hjet : EqOn (iteratedFDeriv ℝ m (F p))
      (iteratedFDeriv ℝ m (metricChartCoefficients p G.inner)) (U p) := by
    intro z hz
    have hnear : F p =ᶠ[𝓝 z] metricChartCoefficients p G.inner :=
      eventually_of_mem ((hU p).mem_nhds hz) (fun _ hz' => hsame p hz')
    exact (hnear.iteratedFDeriv ℝ m).self_of_nhds
  exact ⟨((hconv p m).1).congr_right hjet, fun t ht z hz => by
    rw [← hjet hz]
    exact (hconv p m).2 t ht z hz⟩
-- End of HasRelativeMetricSpeedBound.exists_smooth_metric_limit

end RicciFlow.Geometry.Metric

end

end

section

/-! # The remaining-time metric on the original Hamilton flow

The record rate supplies a quantitative estimate at every late observation time.
In logarithmic time the resulting metric speed is integrable on the fixed tangent
bundle of the original manifold.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hpos hD in
/-- A single positive exponent from the initial positive-Ricci flow controls the
scalar error and trace-free Ricci tensor at every late time on the original M. -/
theorem hamilton_remainingTime_curvature_rate :
    ∃ δ A B : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ᶠ t in 𝓝[<] T, ∀ x : M,
        |(T - t) * P.S.scalar t x - 3 / 2| ≤ A * (T - t) ^ (δ / 4) ∧
        (T - t) * Real.sqrt (traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x) ≤
          B * (T - t) ^ (δ / 2) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, C, hδ, hδ', hC, hpin⟩ :=
    hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  obtain ⟨L, H₀, hL, _, hrecord⟩ :=
    single_record_curvature_rate_of_pinching hT hM hpos P hD hδ hδ' hC hpin
  have hr (s : ℝ) (hs : s ∈ Ico 0 T) (p : M) (hp : IsScalarRecordAt P s p)
      (hlarge : H₀ ≤ P.S.scalar s p) (y : M) :
      |P.S.scalar s y / P.S.scalar s p - 1| ≤ L * (P.S.scalar s p) ^ (-(δ / 4)) := by
    simpa only [neg_div] using
      (hrecord s (by rw [hD]; exact hs) p hp hlarge y).1
  have hscalar := remainingTime_scalar_rate_of_record_rate P hT hM hpos hD hδ hδ'
    (show 0 < δ / 4 by positivity) (by linarith only [hδ]) hC hL.le hpin hr
  have hdefect := eventually_remainingTime_traceFreeRicci_rate P hT hM hpos hD hδ hC hpin
  refine ⟨δ, 4 * (L + 4 * C), 2 * Real.sqrt C, hδ, hδ', by positivity, by positivity, ?_⟩
  filter_upwards [hscalar, hdefect] with t hs he x
  exact ⟨hs x, he x⟩
-- End of hamilton_remainingTime_curvature_rate

private theorem norm_speed_le_scalar_add_defect {u q y a : ℝ}
    (hu : 0 ≤ u) (hq : 0 ≤ q) (ha : a = 4 * u ^ 2 * q + 4 / 3 * y ^ 2) :
    Real.sqrt a ≤ 2 * u * Real.sqrt q + 2 * |y| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [ha, add_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq, sq_abs]
  nlinarith only [sq_nonneg y, mul_nonneg (mul_nonneg hu (Real.sqrt_nonneg q)) (abs_nonneg y)]

include hM hpos hD in
/-- The actual speed tensor in remaining-time units has a uniform positive
power bound near the original finite singular time. -/
theorem hamilton_remainingTime_speed_power :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ hu : 0 < T - t, ∀ x : M,
      let G := scaleMetric (T - t)⁻¹ (inv_pos.mpr hu) (P.S.base.metric t)
      Real.sqrt (normSq0S G x 2 (SolutionOn.remainingTimeMetricSpeed G x)) ≤ C * (T - t) ^ β := by
  obtain ⟨δ, A, B, hδ, _, hA, hB, hr⟩ := hamilton_remainingTime_curvature_rate P hT hM hpos hD
  refine ⟨δ / 4, 2 * B + 2 * A, by positivity, by positivity, ?_⟩
  filter_upwards [hr, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show T - 1 < T by linarith))] with t hrate ht hu x
  let u := T - t
  let g := P.S.base.metric t
  let q := traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := hM.2.2.2
  have hq : 0 ≤ q := by
    change 0 ≤ normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 / 3
    rw [← DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hdim]
    apply normSq0S_nonneg
  change T - 1 < t at ht
  have hrange : u ≤ 1 := by dsimp [u]; linarith only [ht]
  have hexp : u ^ (δ / 2) ≤ u ^ (δ / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hu hrange (by linarith only [hδ])
  obtain ⟨hR, hE⟩ := hrate x
  have heq := SolutionOn.remainingTimeMetricSpeed_norm_sq_original g x hdim hu
  have hb := norm_speed_le_scalar_add_defect hu.le hq heq
  change _ ≤ (2 * B + 2 * A) * u ^ (δ / 4)
  refine hb.trans ?_
  change 2 * u * Real.sqrt q + 2 * |u * P.S.scalar t x - 3 / 2| ≤ _
  change u * Real.sqrt q ≤ B * u ^ (δ / 2) at hE
  change |u * P.S.scalar t x - 3 / 2| ≤ A * u ^ (δ / 4) at hR
  linarith only [hE, hR, mul_le_mul_of_nonneg_left hexp hB]
-- End of hamilton_remainingTime_speed_power

include hM hpos hD in
/-- After choosing one late starting slice, the actual logarithmic family has an
exponentially decaying norm of the speed, uniformly everywhere on M. -/
theorem hamilton_logarithmic_speed_bound :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
      (∀ σ ≥ 0, SolutionOn.logObservationTime T b σ ∈ P.D.regular) ∧
      ∀ σ ≥ 0, ∀ x : M, let G := P.S.remainingTimeMetric T b hb σ
        Real.sqrt (normSq0S G x 2 (SolutionOn.remainingTimeMetricSpeed G x)) ≤
          C * Real.exp (-β * σ) := by
  obtain ⟨β, B, hβ, hB, hbound⟩ := hamilton_remainingTime_speed_power P hT hM hpos hD
  obtain ⟨a, ha, hvalid⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hbound
  let a₀ := max a 0
  have ham : a₀ < T := max_lt ha hT
  let b := (T - a₀) / 2
  have hb : 0 < b := half_pos (sub_pos.mpr ham)
  have hu (σ : ℝ) : 0 < SolutionOn.remainingDuration b σ := SolutionOn.remainingDuration_pos hb σ
  have hq (σ : ℝ) (hσ : 0 ≤ σ) : SolutionOn.logObservationTime T b σ ∈ Ioo a₀ T := by
    have h1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hσ)
    have hle := mul_le_mul_of_nonneg_left h1 hb.le
    change a₀ < T - b * Real.exp (-σ) ∧ T - b * Real.exp (-σ) < T
    constructor
    · dsimp [b] at hle
      dsimp [b]
      linarith only [hle, ham]
    · exact sub_lt_self _ (hu σ)
  refine ⟨b, hb, β, B * b ^ β, hβ, by positivity, ?_, ?_⟩
  · intro σ hσ
    rw [hD]
    exact ⟨(le_max_right a 0).trans_lt (hq σ hσ).1, (hq σ hσ).2⟩
  intro σ hσ x
  let t := SolutionOn.logObservationTime T b σ
  have ht : t ∈ Ioo a T := ⟨(le_max_left a 0).trans_lt (hq σ hσ).1, (hq σ hσ).2⟩
  have heq : T - t = SolutionOn.remainingDuration b σ := by
    dsimp [t, SolutionOn.logObservationTime]
    ring
  have h := hvalid ht (sub_pos.mpr ht.2) x
  dsimp only at h ⊢
  have hscale : (⟨(T - t)⁻¹, inv_pos.mpr (sub_pos.mpr ht.2)⟩ : {c : ℝ // 0 < c}) =
      ⟨(SolutionOn.remainingDuration b σ)⁻¹, inv_pos.mpr (hu σ)⟩ :=
    Subtype.ext (congrArg Inv.inv heq)
  have hmet := congrArg (fun c : {c : ℝ // 0 < c} =>
    scaleMetric c.val c.property (P.S.base.metric t)) hscale
  change scaleMetric (T - t)⁻¹ _ (P.S.base.metric t) = P.S.remainingTimeMetric T b hb σ at hmet
  rw [hmet] at h
  refine h.trans_eq ?_
  rw [heq]
  change B * (b * Real.exp (-σ)) ^ β = _
  rw [Real.mul_rpow hb.le (Real.exp_pos _).le, ← Real.exp_mul]
  rw [show -σ * β = -β * σ by ring]
  ring
-- End of hamilton_logarithmic_speed_bound

include hM hpos hD in
/-- On the original fixed tangent bundle, with no pullbacks, there is a positive
continuous limiting metric. Every mixed component has an exponential tail in
the initial rescaled metric, uniformly across all tangent spaces. -/
theorem hamilton_remainingTime_continuous_metric :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ β A : ℝ, 0 < β ∧ 0 ≤ A ∧
      ∃ L : Bundle.ContinuousRiemannianMetric E (TangentSpace I),
      ∀ σ ≥ 0, ∀ (x : M) (v w : TangentSpace I x),
        let G := P.S.remainingTimeMetric T b hb
        |(G σ).inner x v w - L.inner x v w| ≤ A * Real.exp (-β * σ) *
          Real.sqrt ((G 0).inner x v v) * Real.sqrt ((G 0).inner x w w) := by
  obtain ⟨b, hb, β, C, hβ, hC, ht, hbound⟩ := hamilton_logarithmic_speed_bound P hT hM hpos hD
  let G := P.S.remainingTimeMetric T b hb
  have hr : _root_.RicciFlow.Geometry.Metric.HasRelativeMetricSpeedBound G
      (fun σ => C * Real.exp (-β * σ)) := by
    intro σ hσ x v w
    let S := SolutionOn.remainingTimeMetricSpeed (G σ) x
    have hder := P.S.remainingTimeMetric_hasDerivAt P.isSmooth.isSolution hb (ht σ hσ) x v w
    refine ⟨S (vec2 v w), ?_, ?_⟩
    · apply HasDerivAt.hasDerivWithinAt
      change HasDerivAt (fun r => (G r).inner x v w)
        (SolutionOn.remainingTimeMetricSpeed (G σ) x (vec2 v w)) σ
      rw [SolutionOn.remainingTimeMetricSpeed_apply]
      simpa only [G, SolutionOn.remainingTimeMetric, metricRicciAt_scaleMetric,
        SolutionOn.ricciAt, SolutionFamily.ricciAt] using hder
    · have hnorm := abs_apply_le_norm0S (G σ) x 2 S (vec2 v w)
      have hprod : ∏ i : Fin 2, Real.sqrt ((G σ).inner x (vec2 v w i) (vec2 v w i)) =
          Real.sqrt ((G σ).inner x v v) * Real.sqrt ((G σ).inner x w w) := by
        simp [Fin.prod_univ_two, vec2]
      rw [hprod] at hnorm
      rw [mul_assoc]
      exact hnorm.trans (mul_le_mul_of_nonneg_right (hbound σ hσ x)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  obtain ⟨L, _, htail⟩ := hr.exists_limit_of_exponential hC hβ
  refine ⟨b, hb, β, Real.exp (C / β) * (C / β), hβ, by positivity, L, ?_⟩
  intro σ hσ x v w
  simpa only [mul_assoc] using htail σ hσ x v w
-- End of hamilton_remainingTime_continuous_metric

include hM hpos hD in
/-- The continuous convergence measured in the original observation time has
a power rate. The reference metric is one fixed late slice. -/
theorem hamilton_remainingTime_metric_original_clock :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ β A : ℝ, 0 < β ∧ 0 ≤ A ∧
      ∃ L : Bundle.ContinuousRiemannianMetric E (TangentSpace I),
      ∀ᶠ t in 𝓝[<] T, ∀ hu : 0 < T - t, ∀ (x : M) (v w : TangentSpace I x),
        let G := scaleMetric (T - t)⁻¹ (inv_pos.mpr hu) (P.S.base.metric t)
        let G₀ := P.S.remainingTimeMetric T b hb 0
        |G.inner x v w - L.inner x v w| ≤ A * (T - t) ^ β *
          Real.sqrt (G₀.inner x v v) * Real.sqrt (G₀.inner x w w) := by
  obtain ⟨b, hb, β, B, hβ, hB, L, htail⟩ := hamilton_remainingTime_continuous_metric P hT hM hpos hD
  refine ⟨b, hb, β, B / b ^ β, hβ, by positivity, L, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self T hb))]
    with t ht hu x v w
  change T - b < t at ht
  let u := T - t
  let σ := -Real.log (u / b)
  have hratio : 0 < u / b := div_pos hu hb
  have hσ : 0 ≤ σ := neg_nonneg.mpr (Real.log_nonpos hratio.le
    ((div_le_one hb).mpr (by dsimp [u]; linarith only [ht])))
  have htime : SolutionOn.remainingDuration b σ = u := by
    dsimp [SolutionOn.remainingDuration, σ]
    rw [neg_neg, Real.exp_log hratio]
    field_simp
  have hobs : SolutionOn.logObservationTime T b σ = t := by
    rw [SolutionOn.logObservationTime, htime]
    dsimp [u]
    ring
  have h := htail σ hσ x v w
  dsimp only at h ⊢
  rw [SolutionOn.remainingTimeMetric, scaleMetric_inner, hobs, htime] at h
  have hex : Real.exp (-β * σ) = u ^ β / b ^ β := by
    rw [← Real.div_rpow hu.le hb.le, Real.rpow_def_of_pos hratio]
    congr 1
    dsimp [σ]
    ring
  rw [hex] at h
  calc
    _ ≤ B * (u ^ β / b ^ β) * _ * _ := h
    _ = _ := by ring
-- End of hamilton_remainingTime_metric_original_clock


end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Joint regularity and velocity of the remaining-time metric -/

open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn

private theorem duration_contDiff (b : ℝ) : ContDiff ℝ ∞ (remainingDuration b) :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg)

private theorem log_time_contDiff (T b : ℝ) : ContDiff ℝ ∞ (logObservationTime T b) :=
  contDiff_const.sub (duration_contDiff b)

/-- The open part of the logarithmic clock that maps to regular times of the
original solution. Its initial marked parameter is zero. -/
def logarithmicRegularInterval (D : RealTimeInterval) (T b : ℝ)
    (hzero : logObservationTime T b 0 ∈ D.regular) : RealTimeInterval where
  carrier := logObservationTime T b ⁻¹' D.regular
  regular := logObservationTime T b ⁻¹' D.regular
  initial := 0
  initial_mem := hzero
  regular_subset := Subset.rfl
  regular_isOpen := D.regular_isOpen.preimage (log_time_contDiff T b).continuous
  regular_mem_nhds := (D.regular_isOpen.preimage (log_time_contDiff T b).continuous).mem_nhds

theorem logarithmicRegularInterval_regular_mem_nhds (D : RealTimeInterval) (T b : ℝ)
    (hreg : ∀ σ ≥ 0, logObservationTime T b σ ∈ D.regular) (σ : ℝ) (hσ : 0 ≤ σ) :
    (logarithmicRegularInterval D T b (hreg 0 le_rfl)).regular ∈ 𝓝 σ :=
  (D.regular_isOpen.preimage (log_time_contDiff T b).continuous).mem_nhds (hreg σ hσ)
-- End of logarithmicRegularInterval_regular_mem_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

omit [T2Space M] in
private theorem scaled_metric_tensor (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x : M) : metricTensorField (scaleMetric c hc g) x = c • metricTensorField g x := by
  ext v
  simp only [metricTensorField_apply, scaleMetric_inner, Tensor0SSpace.smul_apply, smul_eq_mul]

/-- Joint smoothness of the actual remaining-time metric. Reparametrize the
original smooth family by the logarithmic clock and multiply its metric tensor
by the smooth positive reciprocal of the remaining time. -/
theorem remainingTimeMetric_family_smooth (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T b : ℝ} (hb : 0 < b)
    (hzero : logObservationTime T b 0 ∈ D.regular) :
    MetricFamilySmoothOn (logarithmicRegularInterval D T b hzero)
      (S.remainingTimeMetric T b hb) := by
  let J := logarithmicRegularInterval D T b hzero
  let f := logObservationTime T b
  let a := fun σ => (remainingDuration b σ)⁻¹
  have hf : ContDiff ℝ ∞ f := log_time_contDiff T b
  have ha : ContDiff ℝ ∞ a := (duration_contDiff b).inv fun σ => (remainingDuration_pos hb σ).ne'
  have hm : MapsTo f J.regular D.regular := fun _ h => h
  have hm' : MapsTo f J.carrier D.carrier := fun _ h => D.regular_subset h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x u v
    exact ha.contDiffOn.mul ((hS.smoothMetric.coeff x u v).comp hf.contDiffOn hm)
  · intro x u v
    exact ha.continuous.continuousOn.mul
      ((hS.smoothMetric.coeff_cont x u v).comp hf.continuous.continuousOn hm')
  · have htime := tensor0SFamilyContinuousOnSet.comp_time
      hS.smoothMetric.metricTensor_cont hf.continuous hm'
    have hparam : Continuous (fun q : {σ : ℝ // σ ∈ J.carrier} × M => a q.1.1) :=
      ha.continuous.comp (continuous_subtype_val.comp continuous_fst)
    have h := tensor0SFamilyContinuousOnSet.smul (f := fun σ _ => a σ) hparam htime
    simpa only [remainingTimeMetric, scaled_metric_tensor] using! h
  · intro Idx _ frame u hframe i j
    have hf' := (contMDiff_iff_contDiff.mpr hf).comp
      (contMDiff_fst : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ))
    have ha' := (contMDiff_iff_contDiff.mpr ha).comp
      (contMDiff_fst : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ))
    have hm'' : MapsTo (fun p : ℝ × M => (f p.1, p.2)) (J.regular ×ˢ u) (D.regular ×ˢ u) :=
      fun _ h => ⟨hm h.1, h.2⟩
    have hcomp := (hS.smoothMetric.frameCompSmooth frame hframe i j).comp
      (hf'.prodMk contMDiff_snd).contMDiffOn hm''
    exact ha'.contMDiffOn.mul hcomp
-- End of remainingTimeMetric_family_smooth

/-- At any regular logarithmic time the derivative of the metric pairing is
the displayed speed tensor evaluated on the same two fixed tangent vectors. -/
theorem remainingTimeMetricSpeed_hasDerivAt (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T b σ : ℝ} (hb : 0 < b)
    (ht : logObservationTime T b σ ∈ D.regular) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s => (S.remainingTimeMetric T b hb s).inner x u v)
      (remainingTimeMetricSpeed (S.remainingTimeMetric T b hb σ) x (vec2 u v)) σ := by
  have h := S.remainingTimeMetric_hasDerivAt hS hb ht x u v
  have he : remainingTimeMetricSpeed (S.remainingTimeMetric T b hb σ) x (vec2 u v) =
      (S.remainingTimeMetric T b hb σ).inner x u v -
        2 * S.ricciAt (logObservationTime T b σ) x (vec2 u v) := by
    change metricTensorField (S.remainingTimeMetric T b hb σ) x (vec2 u v) -
      2 * metricRicciAt (S.remainingTimeMetric T b hb σ) x (vec2 u v) = _
    rw [remainingTimeMetric, metricRicciAt_scaleMetric, metricTensorField_apply]
    rfl
  rwa [he]
-- End of remainingTimeMetricSpeed_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.SolutionOn

end

end

section

/-! # Spatial derivatives of Hamilton's remaining-time metric speed -/

open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

namespace RicciFlow.TensorInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- On complete moving metrics, a uniform exponential bound on a covariant
tensor and uniform bounds on all higher spatial derivatives give an exponential
bound on each derivative. At each step the trial geodesic length is the
square root of the previous exponential factor. -/
theorem iterCov_decay_of_bounded_higher (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ σ, RiemannianMetricComplete (g σ)) {s : ℕ}
    (W : ℝ → Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {C β : ℝ} (hzero : ∀ᶠ σ in atTop, ∀ x : M,
      √(normSq0S (g σ) x s (W σ x)) ≤ C * Real.exp (-β * σ))
    (hhigher : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ σ in atTop, ∀ x : M,
      √(normSq0S (g σ) x (s + (j + 2)) (iterCov (g σ) s (W σ) (j + 2) x)) ≤ B) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ σ in atTop, ∀ x : M,
      √(normSq0S (g σ) x (s + j) (iterCov (g σ) s (W σ) j x)) ≤
        A * Real.exp (-(β / 2 ^ j) * σ) := by
  induction j with
  | zero =>
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    filter_upwards [hzero] with σ hσ
    intro x
    simpa only [pow_zero, div_one] using!
      (hσ x).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.exp_pos _).le)
  | succ j ih =>
    obtain ⟨A, hA, hfirst⟩ := ih
    obtain ⟨B, hB, hsecond⟩ := hhigher j
    let D := √(Module.finrank ℝ E : ℝ) * (2 * A + B / 2)
    refine ⟨D, by dsimp only [D]; positivity, ?_⟩
    filter_upwards [hfirst, hsecond] with σ hAσ hBσ
    let r := Real.exp (-(β / 2 ^ (j + 1)) * σ)
    have hr : 0 < r := Real.exp_pos _
    have hpow : Real.exp (-(β / 2 ^ j) * σ) = r ^ 2 := by
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1
      rw [pow_succ]
      push_cast
      ring
    intro x
    have h := gradient_norm_le_of_complete (g σ) (hg σ) (iterCov (g σ) s (W σ) j)
      hAσ hBσ x hr
    change _ ≤ D * r
    apply h.trans_eq
    rw [hpow]
    have hfrac : 2 * (A * r ^ 2) / r = 2 * A * r := by field_simp
    rw [hfrac]
    dsimp only [D]
    ring
-- End of iterCov_decay_of_bounded_higher

end RicciFlow.TensorInterpolation

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- All positive spatial derivatives of the metric vanish. For the logarithmic
metric speed their Hilbert–Schmidt norms therefore equal twice the Ricci
derivative norms. -/
theorem norm_iterCov_remainingTimeMetricSpeed (g : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    √(normSq0S g x (2 + (j + 1)) (iterCov g 2 (remainingTimeMetricSpeed g) (j + 1) x)) =
      2 * √(normSq0S g x (2 + (j + 1)) (iterCov g 2 (metricRicci g) (j + 1) x)) := by
  rw [remainingTimeMetricSpeed, iterCov_sub, iterCov_metric_zero,
    Geometry.Tensor.iterCov_smul, zero_sub]
  change √(normSq0S g x _ (-((2 : ℝ) • (iterCov g 2 (metricRicci g) (j + 1) x)))) = _
  rw [← neg_smul, sqrt_normSq0S_smul]
  norm_num
-- End of norm_iterCov_remainingTimeMetricSpeed

end DifferentialGeometry.PDE.RicciFlow.SolutionOn

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open SolutionOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

private theorem shifted_interval_sets {D : RealTimeInterval}
    (hD : D = RealTimeInterval.closedOpen 0 T hT) (τ k : ℝ) (hk : 0 < k)
    (ht : τ ∈ D.carrier) (hends : k * (0 - τ) < k * (T - τ)) :
    let D' := RealTimeInterval.closedOpen (k * (0 - τ)) (k * (T - τ)) hends
    (parabolicInterval D τ k ht).carrier = D'.carrier ∧
      (parabolicInterval D τ k ht).regular = D'.regular := by
  subst D
  exact ⟨parabolicInterval_closedOpen_carrier_eq hT hk ht,
    parabolicInterval_closedOpen_regular_eq hT hk ht⟩

omit [SigmaCompactSpace M] in
private theorem normSq_iterCovRm_of_solution {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (k : ℕ) (x : M) :
    let g := S.base.metric t
    nablaKRm04NormSqIntrinsic S k t x =
      normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x) := by
  dsimp only
  rw [nablaKRm04NormSqIntrinsic, nablaKRm_eq_iterCov]
  rfl

include hM hD hpos in
/-- A fixed terminal scalar bound in remaining-time units controls every order
of the actual curvature derivatives: apply Shi on the genuine backward slab
from rescaled time −2 to the interior time zero. -/
theorem remainingTimeMetric_curvature_derivatives_bounded {b K : ℝ} (hb : 0 < b)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) ≤ D := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨u, hu, hU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hscalar
  let a := max u 0
  have haT : a < T := max_lt hu hT
  have ha0 : 0 ≤ a := le_max_right _ _
  let C := |K| + 1
  let F := √(3 : ℝ) * C
  have hC : 0 < C := by dsimp only [C]; positivity
  have hF : 0 < F := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hC
  let D := shiCompleteGlobalBound (Module.finrank ℝ E) j * F * (1 + √F)^j
  refine ⟨D, by
    exact mul_nonneg (mul_nonneg (shiCompleteGlobalBound_nonneg _ _) hF.le)
      (pow_nonneg (by positivity) _), ?_⟩
  have hlim : Tendsto (remainingDuration b) atTop (𝓝 0) := by
    change Tendsto (fun σ : ℝ => b * Real.exp (-σ)) atTop (𝓝 0)
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := b)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [hlim.eventually_lt_const (show 0 < (T - a) / 4 by linarith)] with σ hsmall
  intro x
  let d := remainingDuration b σ
  let τ := logObservationTime T b σ
  let k := d⁻¹
  have hd : 0 < d := remainingDuration_pos hb _
  have hk : 0 < k := inv_pos.mpr hd
  have hτeq : τ = T - d := rfl
  change d < _ at hsmall
  have hτ0 : 0 < τ := by linarith
  have hτT : τ < T := by linarith
  have hτ : τ ∈ P.D.carrier := by rw [hD]; exact ⟨hτ0.le, hτT⟩
  let S := parabolicSolution P.S τ k hk hτ
  have hends : k * (0 - τ) < k * (T - τ) := mul_lt_mul_of_pos_left (by linarith) hk
  let D' := RealTimeInterval.closedOpen (k * (0 - τ)) (k * (T - τ)) hends
  let S' := S.cast D'
  have hsets := shifted_interval_sets hT hD τ k hk hτ hends
  have hflow : IsSolutionOn S' := isSolutionOn_cast (parabolicSolution_isSolutionOn P.S
    P.isSmooth.isSolution τ k hk hτ) hsets.1 hsets.2
  have hcurv (s : ℝ) (hs : s ∈ Icc (-2) 0) (y : M) :
      nablaKRm04NormSqIntrinsic S' 0 s y ≤ F ^ 2 := by
    rw [show nablaKRm04NormSqIntrinsic S' 0 s y = _ from
      nablaKRm04NormSqIntrinsic_cast (D' := D') S 0 s y]
    let t := parabolicTime τ k s
    have hteq : t = τ + s * d := by simp only [t, parabolicTime, k, div_inv_eq_mul]
    have hslo := mul_le_mul_of_nonneg_right hs.1 hd.le
    have hshi := mul_nonpos_of_nonpos_of_nonneg hs.2 hd.le
    have htlate : a < t := by linarith
    have htτ : t ≤ τ := by linarith
    have ht0 : 0 ≤ t := ha0.trans htlate.le
    have htT : t < T := htτ.trans_lt hτT
    have htm : t ∈ P.D.carrier := by rw [hD]; exact ⟨ht0, htT⟩
    have hRold := hamilton_scalar_positive hT hM g₀ hpos P hD t htm y
    have hRbound := hU (show t ∈ Ioo u T from ⟨(le_max_left _ _).trans_lt htlate, htT⟩) y
    let g := S.base.metric s
    have hsR : metricScalarAt g y = d * P.S.scalar t y := by
      have eq := congrFun (congrFun (parabolicSolution_scalar P.S τ k hk hτ) s) y
      simpa only [k, inv_inv] using! eq
    have hr0 : 0 ≤ metricScalarAt g y := hsR ▸ mul_nonneg hd.le hRold.le
    have hrC : metricScalarAt g y ≤ C := by
      rw [hsR]
      apply (mul_le_mul_of_nonneg_right (show d ≤ T - t by linarith) hRold.le).trans
      exact hRbound.trans ((le_abs_self K).trans (by dsimp only [C]; linarith))
    have hRic := hamilton_ricci_nonnegative hT hM hpos P hD τ hτ0.le hτT t ⟨ht0, htτ⟩ y
    have hh := DimensionThree.normSq_riemann_le_three_mul_scalar_sq_of_ricci_nonneg g y hM.2.2.2
      (by
        intro v
        change 0 ≤ metricRicciAt (scaleMetric k hk (P.S.base.metric t)) y (vec2 v v)
        rw [metricRicciAt_scaleMetric]
        exact hRic v)
    change normSq0S g y 4 (metricRm04At g y) ≤ F ^ 2
    dsimp only [F]
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    exact hh.trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hrC) (by norm_num))
  have hstart : k * (0 - τ) < -2 := by
    dsimp only [k]
    rw [← div_eq_inv_mul, div_lt_iff₀ hd]
    linarith
  have hshi := shi_positive_slab_of_solution S' hflow (a₀ := -2) (a := -1) (b := 0)
    (K := F) hstart (by norm_num) (mul_pos hk (sub_pos.mpr hτT)) hF
    (RiemannianMetricComplete.of_compact _) hcurv j 0 (by constructor <;> norm_num) x
  rw [show nablaKRm04NormSqIntrinsic S' j 0 x = _ from
    nablaKRm04NormSqIntrinsic_cast (D' := D') S j 0 x] at hshi
  have hzero : S.base.metric 0 = P.S.remainingTimeMetric T b hb σ := by
    simp only [S, parabolicSolution_metric, parabolicTime_zero, remainingTimeMetric, k, d, τ]
  rw [normSq_iterCovRm_of_solution S 0 j x, hzero] at hshi
  simpa only [show (-1 : ℝ) - (-2) = 1 by norm_num, Real.sqrt_one, div_one] using hshi
-- End of remainingTimeMetric_curvature_derivatives_bounded

include hM hD hpos in
/-- The actual speed of the logarithmic metric has exponentially decaying
covariant derivatives of every order. An assumed zeroth-order speed rate and
the original scalar curvature bound are the only estimates supplied. -/
theorem remainingTimeMetric_speed_derivatives_decay {b K C β : ℝ} (hb : 0 < b)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K)
    (hspeed : ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x 2 (remainingTimeMetricSpeed g x)) ≤ C * Real.exp (-β * σ)) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x (2 + j) (iterCov g 2 (remainingTimeMetricSpeed g) j x)) ≤
        A * Real.exp (-(β / 2 ^ j) * σ) := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  let : CompactSpace M := hM.1
  let G := P.S.remainingTimeMetric T b hb
  refine RicciFlow.TensorInterpolation.iterCov_decay_of_bounded_higher G
    (fun σ => RiemannianMetricComplete.of_compact _) (fun σ => remainingTimeMetricSpeed (G σ))
    hspeed ?_ j
  intro k
  obtain ⟨D, hD0, hbound⟩ := remainingTimeMetric_curvature_derivatives_bounded hT hM hpos P hD
    hb hscalar (k + 2)
  refine ⟨2 * (√(3 : ℝ) * D), by positivity, ?_⟩
  filter_upwards [hbound] with σ hσ
  intro x
  rw [norm_iterCov_remainingTimeMetricSpeed]
  have hh := Real.sqrt_le_sqrt (_root_.RicciFlow.TraceFreeRicci.normSq_iterCov_ricci_le
    (k := k + 2) (G σ) x)
  rw [hM.2.2.2, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hh
  exact mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (hσ x) (Real.sqrt_nonneg _))) (by norm_num)
-- End of remainingTimeMetric_speed_derivatives_decay

include hM hD hpos in
/-- The exponential bounds for each derivative have a finite, explicitly
evaluated tail integral, uniform in the spatial point. -/
theorem remainingTimeMetric_speed_integrable_majorant {b K C β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K)
    (hspeed : ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x 2 (remainingTimeMetricSpeed g x)) ≤ C * Real.exp (-β * σ)) (j : ℕ) :
    let γ := β / 2 ^ j
    ∃ A σ₀ : ℝ, 0 < γ ∧ 0 ≤ A ∧
      (∀ σ ≥ σ₀, ∀ x : M,
        let g := P.S.remainingTimeMetric T b hb σ
        √(normSq0S g x (2 + j) (iterCov g 2 (remainingTimeMetricSpeed g) j x)) ≤
          A * Real.exp (-γ * σ)) ∧
      ∀ a : ℝ, IntegrableOn (fun s : ℝ => A * Real.exp (-γ * s)) (Ioi a) ∧
        ∫ s in Ioi a, A * Real.exp (-γ * s) = A / γ * Real.exp (-γ * a) := by
  obtain ⟨A, hA, hdecay⟩ := remainingTimeMetric_speed_derivatives_decay hT hM hpos P hD
    hb hscalar hspeed j
  obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp hdecay
  let γ := β / 2 ^ j
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨A, σ₀, hγ, hA, hσ₀, ?_⟩
  intro a
  have hint := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) a
  refine ⟨hint.const_mul A, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hγ)]
  ring
-- End of remainingTimeMetric_speed_integrable_majorant

omit [SigmaCompactSpace M] in
include hM in
private theorem norm_curvature_derivative_on_window (g : ℝ → SmoothRiemannianMetric I M)
    {J : RealTimeInterval} (hg : MetricFamilySmoothOn J g) {a : ℝ} (ha : 0 < a)
    (hreg : Icc 0 a ⊆ J.regular) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc 0 a, ∀ x : M,
      √(normSq0S (g σ) x (4 + j) (iterCov (g σ) 4 (metricRm04 (g σ)) j x)) ≤ B := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  have hgram (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (g p.1) x₀ p.2 i j) (Icc 0 a ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    apply (hg.frameCompSmooth (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber x₀)
      (by
        rw [DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber_eq_localFrame]
        exact (trivializationAt E (TangentSpace I) x₀).isLocalFrameOn_localFrame_baseSet
          I ∞ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) i j).mono
    exact Set.prod_mono hreg Subset.rfl
  have hc := (covariantRiemannNormSq_contMDiffOn g (Icc 0 a) (uniqueDiffOn_Icc ha)
    hgram j).continuousOn
  have hcont := Real.continuous_sqrt.comp_continuousOn hc
  have hcomp : IsCompact (Icc 0 a ×ˢ (univ : Set M)) := isCompact_Icc.prod hM.1.isCompact_univ
  obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hcont).bddAbove
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro σ hσ x
  apply (hB (show _ ∈ _ from ⟨(σ, x), ⟨hσ, mem_univ _⟩, rfl⟩)).trans (le_max_right _ _)

include hM hD hpos in
/-- If the logarithmic clock starts at a regular time, each derivative has
one exponential upper bound for the whole half-line. The finite interval before
the late estimate starts is covered by joint smoothness and spatial compactness. -/
theorem remainingTimeMetric_speed_derivatives_on_halfLine {b K C β : ℝ} (hb : 0 < b)
    (hβ : 0 < β) (hreg : ∀ σ ≥ 0, logObservationTime T b σ ∈ P.D.regular)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K)
    (hspeed : ∀ σ ≥ 0, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x 2 (remainingTimeMetricSpeed g x)) ≤ C * Real.exp (-β * σ)) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ σ ≥ 0, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x (2 + j) (iterCov g 2 (remainingTimeMetricSpeed g) j x)) ≤
        A * Real.exp (-(β / 2 ^ j) * σ) := by
  let G := P.S.remainingTimeMetric T b hb
  cases j with
  | zero =>
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro σ hσ x
    simpa only [pow_zero, div_one] using!
      (hspeed σ hσ x).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.exp_pos _).le)
  | succ j =>
    have hlh := ((eventually_ge_atTop (0 : ℝ))).mono hspeed
    obtain ⟨A, hA, hlate⟩ := remainingTimeMetric_speed_derivatives_decay hT hM hpos P hD
      hb hscalar hlh (j + 1)
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hlate
    let a := max 1 t₀
    have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
    let γ := β / 2 ^ (j + 1)
    have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
    let J := logarithmicRegularInterval P.D T b (hreg 0 le_rfl)
    have hg := remainingTimeMetric_family_smooth P.S P.isSmooth.isSolution hb (hreg 0 le_rfl)
    have hJ : Icc 0 a ⊆ J.regular := fun σ hσ => hreg σ hσ.1
    obtain ⟨B, hB, hearly⟩ := norm_curvature_derivative_on_window hM G hg ha hJ (j + 1)
    let D := 2 * (√(3 : ℝ) * B)
    have hD0 : 0 ≤ D := by dsimp only [D]; positivity
    let F := max A (D * Real.exp (γ * a))
    refine ⟨F, hA.trans (le_max_left _ _), ?_⟩
    intro σ hσ x
    by_cases hl : a ≤ σ
    · exact (ht₀ σ ((le_max_right _ _).trans hl) x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hσa := le_of_not_ge hl
    have hh := Real.sqrt_le_sqrt (_root_.RicciFlow.TraceFreeRicci.normSq_iterCov_ricci_le
      (k := j + 1) (G σ) x)
    rw [hM.2.2.2, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hh
    change √(normSq0S (G σ) x _ (iterCov (G σ) 2 (remainingTimeMetricSpeed (G σ)) (j + 1) x)) ≤ _
    rw [norm_iterCov_remainingTimeMetricSpeed]
    have hraw : _ ≤ D := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (hearly σ ⟨hσ, hσa⟩ x) (Real.sqrt_nonneg _)))
      (by norm_num)
    apply hraw.trans
    have he := Real.one_le_exp (mul_nonneg hγ (sub_nonneg.mpr hσa))
    calc
      D ≤ D * Real.exp (γ * (a - σ)) := le_mul_of_one_le_right hD0 he
      _ = (D * Real.exp (γ * a)) * Real.exp (-γ * σ) := by
        rw [show γ * (a - σ) = γ * a + -γ * σ by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
-- End of remainingTimeMetric_speed_derivatives_on_halfLine

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Integrating the variation of the Levi–Civita connection

A uniform bound on the first covariant derivative of the metric velocity bounds
the velocity of the connection. Integrating against fixed tangent vectors gives
control of the difference from the initial connection.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology _root_.Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Length of a tangent vector in a specified metric. -/
abbrev metricVectorLength (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- The operator norm of a vector can be recovered by testing all its metric pairings. -/
private theorem length_le_of_pairings (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w, |g.inner x v w| ≤ C * metricVectorLength g x w) : metricVectorLength g x v ≤ C := by
  by_cases hv : v = 0
  · simpa [hv, metricVectorLength] using hC
  have hp := g.pos x v hv
  have hs := Real.sqrt_pos.mpr hp
  have hh := h v
  rw [abs_of_pos hp, ← Real.mul_self_sqrt hp.le] at hh
  exact le_of_mul_le_mul_right hh hs

variable [FiniteDimensional ℝ E]

/-- The time derivative of this actual metric family is the given field on every
fixed pair of tangent vectors. -/
def IsMetricVelocity (g : ℝ → SmoothRiemannianMetric I M)
    (v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) : Prop :=
  ∀ t ≥ 0, ∀ (x : M) (u w : TangentSpace I x),
    HasDerivAt (fun r => (g r).inner x u w) ((v t) x (vec2 u w)) t

/-- A bound for the covariant derivative of the metric velocity in moving lengths. -/
def HasCovariantVelocityBound (g : ℝ → SmoothRiemannianMetric I M)
    (v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (a : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ (x : M) (u w z : TangentSpace I x),
    |totalNabla0SFun 2 (LeviCivita (g t)) (v t) x (Fin.cons u (vec2 w z))| ≤
      a t * metricVectorLength (g t) x u * metricVectorLength (g t) x w *
        metricVectorLength (g t) x z

omit [FiniteDimensional ℝ E] in
private theorem length_comparison_of_speed {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ t ≥ 0, 0 ≤ a t) {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace I x) :
    let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
    metricVectorLength (g t) x v ≤ C * metricVectorLength (g 0) x v ∧
      metricVectorLength (g 0) x v ≤ C * metricVectorLength (g t) x v := by
  obtain ⟨hl, hu⟩ := h.metric_equivalence hi ha ht x v
  let A := ∫ r in Ioi 0, a r
  have hl' : (g 0).inner x v v ≤ Real.exp A * (g t).inner x v v := by
    calc
      _ = Real.exp A * (Real.exp (-A) * (g 0).inner x v v) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
  constructor
  · simpa only [Real.sqrt_mul (Real.exp_pos _).le] using Real.sqrt_le_sqrt hu
  · simpa only [Real.sqrt_mul (Real.exp_pos _).le] using Real.sqrt_le_sqrt hl'

variable [T2Space M] [BoundarylessManifold I M]

/-- The three terms in the connection variation bound its length by three halves
times the bound for the first covariant derivative of the metric velocity. -/
theorem HasCovariantVelocityBound.connection_variation_le
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {a : ℝ → ℝ}
    (h : HasCovariantVelocityBound g v a) (ha : ∀ t ≥ 0, 0 ≤ a t)
    (hg : MetricFamilySmoothOn (I := I) D g) (hv : IsMetricVelocity g v)
    {t : ℝ} (ht : 0 ≤ t) (hreg : D.regular ∈ 𝓝 t) (x : M) (u w : TangentSpace I x) :
    metricVectorLength (g t) x (leviCivitaVariation g t x w u) ≤
      (3 / 2 : ℝ) * a t * metricVectorLength (g t) x u * metricVectorLength (g t) x w := by
  apply length_le_of_pairings _ _ _ (by
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg (by norm_num) (ha t ht))
  intro z
  have hK := leviCivita_variation_koszul_of_metricFamilySmoothOn hg hreg (v t)
    (hv t ht) x u w z
  let P (u w z : TangentSpace I x) :=
    totalNabla0SFun 2 (LeviCivita (g t)) (v t) x (Fin.cons u (vec2 w z))
  have hu := h t ht x u w z
  have hw := h t ht x w u z
  have hz := h t ht x z u w
  have hsum : |2 * (g t).inner x (leviCivitaVariation g t x w u) z| ≤
      |P u w z| + |P w u z| + |P z u w| := by
    rw [hK]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hsum
  dsimp only [P] at hsum
  linarith only [hsum, hu, hw, hz]

/-- A pointwise bound on the first moving covariant derivative controls the
actual change of the connection from time s to time t, in initial metric units. -/
theorem HasCovariantVelocityBound.connection_difference_le
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {a b : ℝ → ℝ}
    (h : HasCovariantVelocityBound g v b) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hbInt : IntegrableOn b (Ioi 0)) (hg : MetricFamilySmoothOn (I := I) D g)
    (hv : IsMetricVelocity g v) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hspeed : HasRelativeMetricSpeedBound g a) (haInt : IntegrableOn a (Ioi 0))
    (ha : ∀ t ≥ 0, 0 ≤ a t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : M) (u w : TangentSpace I x) :
    let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
    metricVectorLength (g 0) x
      (CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g s)) x w u) ≤
      (3 / 2 : ℝ) * C ^ 3 * (∫ r in s..t, b r) *
        metricVectorLength (g 0) x u * metricVectorLength (g 0) x w := by
  let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
  let W := metricVectorLength (g 0) x w
  let U := metricVectorLength (g 0) x u
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hB : IntervalIntegrable b volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (hbInt.mono_set (fun r hr => hs.trans_lt hr.1))
  have hbi : 0 ≤ ∫ r in s..t, b r := intervalIntegral.integral_nonneg hst
    (fun r hr => hb r (hs.trans hr.1))
  apply length_le_of_pairings _ _ _ (by positivity)
  intro z
  let Z := metricVectorLength (g 0) x z
  let K := (3 / 2 : ℝ) * C ^ 3 * U * W * Z
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  let f (r : ℝ) := (g 0).inner x z ((LeviCivita (g r)) Y x u)
  let d (r : ℝ) := (g 0).inner x z (leviCivitaVariation g r x w u)
  have hf (r : ℝ) (hr : 0 ≤ r) : HasDerivAt f (d r) r := by
    have hd := leviCivita_hasDerivAt_of_metric_deriv g (v r) r (hv r hr)
      (fun A B y => by
        simpa using (hg.pairSmoothAt (x := y) (hreg r hr) ![A, B]).of_le
          (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
      Y.mdifferentiableAt u
    rw [hY] at hd
    exact ((g 0).inner x z).hasFDerivAt.comp_hasDerivAt r hd |>.congr_deriv (by simp [d])
  have hd (r : ℝ) (hr : 0 ≤ r) : |d r| ≤ K * b r := by
    let A := leviCivitaVariation g r x w u
    have hA := (length_comparison_of_speed hspeed haInt ha hr x A).2
    have hu := (length_comparison_of_speed hspeed haInt ha hr x u).1
    have hw := (length_comparison_of_speed hspeed haInt ha hr x w).1
    have hvar := h.connection_variation_le hb hg hv hr (hreg r hr) x u w
    have hprod : metricVectorLength (g r) x u * metricVectorLength (g r) x w ≤ (C * U) * (C * W) :=
      mul_le_mul hu hw (Real.sqrt_nonneg _) (mul_nonneg hC hU)
    have hvar' : metricVectorLength (g r) x A ≤ (3 / 2 * b r) *
        (metricVectorLength (g r) x u * metricVectorLength (g r) x w) := by
      simpa only [mul_assoc] using hvar
    have hA' : metricVectorLength (g 0) x A ≤ C * ((3 / 2 * b r) * ((C * U) * (C * W))) :=
      hA.trans (mul_le_mul_of_nonneg_left (hvar'.trans
        (mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) (hb r hr)))) hC)
    calc
      |d r| ≤ Z * metricVectorLength (g 0) x A :=
        SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic _ x z A
      _ ≤ Z * (C * ((3 / 2 * b r) * ((C * U) * (C * W)))) :=
        mul_le_mul_of_nonneg_left hA' hZ
      _ = K * b r := by dsimp only [K]; ring
  have hinc : |f t - f s| ≤ ∫ r in s..t, K * b r := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hst
      (fun r hr => (hf r (hs.trans hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hf r (hs.trans hr.1.le)).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall (fun r hr => ?_)) (hB.const_mul K)
    rw [(hf r (hs.trans hr.1.le)).deriv, Real.norm_eq_abs]
    exact hd r (hs.trans hr.1.le)
  have hdiff := IsCovariantDerivativeOn.difference_apply
    (LeviCivita (g t)).isCovariantDerivativeOnUniv
    (LeviCivita (g s)).isCovariantDerivativeOnUniv (mem_univ x) Y.mdifferentiableAt
  rw [(g 0).symm x _ z, ← hY]
  change |(g 0).inner x z (((LeviCivita (g t)).isCovariantDerivativeOnUniv.difference
    (LeviCivita (g s)).isCovariantDerivativeOnUniv x (Y x)) u)| ≤ _
  rw [hdiff, sub_apply, map_sub]
  rw [intervalIntegral.integral_const_mul] at hinc
  exact hinc.trans_eq (by dsimp only [K, C, U, W, Z]; rw [hY]; ring)

omit [BoundarylessManifold I M] in
private theorem totalNabla_difference_two
    (D D₀ : CovariantDerivative I E (TangentSpace I : M → Type _))
    (v : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    (x : M) (u w z : TangentSpace I x) :
    totalNabla0SFun 2 D₀ v x (Fin.cons u (vec2 w z)) =
      totalNabla0SFun 2 D v x (Fin.cons u (vec2 w z)) +
      v x (vec2 (CovariantDerivative.difference D D₀ x w u) z) +
      v x (vec2 w (CovariantDerivative.difference D D₀ x z u)) := by
  obtain ⟨X, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x u
  obtain ⟨Y, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  obtain ⟨Z, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x z
  simp only [totalNabla0SFun_apply_section]
  have H := nabla0SFun_sub_cov_two D D₀ X Y Z v x
  change nabla0SFun 2 D X v x (vec2 (Y x) (Z x)) - nabla0SFun 2 D₀ X v x (vec2 (Y x) (Z x)) =
    -(v x (vec2 (CovariantDerivative.difference D D₀ x (Y x) (X x)) (Z x)) +
      v x (vec2 (Y x) (CovariantDerivative.difference D D₀ x (Z x) (X x)))) at H
  linarith only [H]

/-- A uniform moving-norm bound on the metric velocity and its first covariant
derivative yields an integrable bound for the first derivative taken with the
single fixed initial connection. All vectors and all norms in the conclusion
use the initial metric. -/
theorem HasCovariantVelocityBound.fixed_first_velocity_bound
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {a b : ℝ → ℝ}
    (h : HasCovariantVelocityBound g v b) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hbInt : IntegrableOn b (Ioi 0)) (hg : MetricFamilySmoothOn (I := I) D g)
    (hv : IsMetricVelocity g v) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (haInt : IntegrableOn a (Ioi 0)) (ha : ∀ t ≥ 0, 0 ≤ a t)
    (hzero : ∀ t ≥ 0, ∀ (x : M) (u w : TangentSpace I x),
      |(v t) x (vec2 u w)| ≤ a t * metricVectorLength (g t) x u * metricVectorLength (g t) x w) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ (∀ t ≥ 0, 0 ≤ B t) ∧
      ∀ t ≥ 0, ∀ (x : M) (u w z : TangentSpace I x),
        |totalNabla0SFun 2 (LeviCivita (g 0)) (v t) x (Fin.cons u (vec2 w z))| ≤
          B t * metricVectorLength (g 0) x u * metricVectorLength (g 0) x w *
            metricVectorLength (g 0) x z := by
  let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
  let K := (3 / 2 : ℝ) * C ^ 3 * (∫ r in Ioi 0, b r)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hbi : 0 ≤ ∫ r in Ioi 0, b r := setIntegral_nonneg measurableSet_Ioi
    (fun r hr => hb r hr.le)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hs : HasRelativeMetricSpeedBound g a :=
    fun t ht x u w => ⟨_, (hv t ht x u w).hasDerivWithinAt, hzero t ht x u w⟩
  let B (t : ℝ) := C ^ 3 * b t + (2 * C ^ 2 * K) * a t
  refine ⟨B, (hbInt.const_mul _).add (haInt.const_mul _), fun t ht => ?_, fun t ht x u w z => ?_⟩
  · dsimp only [B]
    exact add_nonneg (mul_nonneg (pow_nonneg hC _) (hb t ht))
      (mul_nonneg (by positivity) (ha t ht))
  · let L := metricVectorLength (g 0) x
    let N := metricVectorLength (g t) x
    let A := CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g 0)) x
    have hL (y : TangentSpace I x) : 0 ≤ L y := Real.sqrt_nonneg _
    have hN (y : TangentSpace I x) : 0 ≤ N y := Real.sqrt_nonneg _
    have hcmp (y : TangentSpace I x) : N y ≤ C * L y := (length_comparison_of_speed
      hs haInt ha ht x y).1
    have htail := intervalIntegral.integral_interval_add_Ioi hbInt
      (hbInt.mono_set (Ioi_subset_Ioi ht))
    have hnonneg : 0 ≤ ∫ r in Ioi t, b r := setIntegral_nonneg measurableSet_Ioi
      (fun r hr => hb r (ht.trans hr.le))
    have hA (w' u' : TangentSpace I x) : L (A w' u') ≤ K * L u' * L w' := by
      apply (h.connection_difference_le hb hbInt hg hv hreg hs haInt ha (s := 0) le_rfl ht
        x u' w').trans
      apply mul_le_mul_of_nonneg_right _ (hL w')
      apply mul_le_mul_of_nonneg_right _ (hL u')
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 3 / 2 * C ^ 3 by positivity)
      linarith
    have hpair (y y' : TangentSpace I x) :
        |(v t) x (vec2 y y')| ≤ (C ^ 2 * a t) * L y * L y' := by
      calc
        _ ≤ a t * N y * N y' := hzero t ht x y y'
        _ ≤ a t * (C * L y) * (C * L y') := mul_le_mul
          (mul_le_mul_of_nonneg_left (hcmp y) (ha t ht)) (hcmp y') (hN y')
          (mul_nonneg (ha t ht) (mul_nonneg hC (hL y)))
        _ = _ := by ring
    have hmove : |totalNabla0SFun 2 (LeviCivita (g t)) (v t) x (Fin.cons u (vec2 w z))| ≤
        (C ^ 3 * b t) * L u * L w * L z := by
      calc
        _ ≤ b t * N u * N w * N z := h t ht x u w z
        _ ≤ b t * (C * L u) * (C * L w) * (C * L z) := by
          apply mul_le_mul _ (hcmp z) (hN z) (by positivity [hb t ht, hL u, hL w])
          apply mul_le_mul _ (hcmp w) (hN w) (by positivity [hb t ht, hL u])
          exact mul_le_mul_of_nonneg_left (hcmp u) (hb t ht)
        _ = _ := by ring
    have h₁ : |(v t) x (vec2 (A w u) z)| ≤ (C ^ 2 * a t) * (K * L u * L w) * L z := by
      apply (hpair (A w u) z).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA w u) (by
        positivity [ha t ht])) (hL z)
    have h₂ : |(v t) x (vec2 w (A z u))| ≤ (C ^ 2 * a t) * L w * (K * L u * L z) := by
      apply (hpair w (A z u)).trans
      exact mul_le_mul_of_nonneg_left (hA z u) (by positivity [ha t ht, hL w])
    rw [totalNabla_difference_two (LeviCivita (g t)) (LeviCivita (g 0))]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add hmove h₁)) h₂).trans_eq
    dsimp only [B, L]
    ring


end RicciFlow.Geometry.Metric

end

end

section

/-
This file adapts the frame estimates of qinz1yang/differential-geometry,
Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Tower.lean, from Ricci curvature to a
general smooth covariant two-tensor. The original and this adaptation are licensed
under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Modifications by the Ricci Flow Stacks Project contributors, 2026.
-/



/-! # A two-tensor's highest derivative under a change of metric

The comparison for fixed and moving connections used in Hamilton compactness
is linear in the moving tensor bounds and affine in the highest derivative of
the moving metric. We isolate the version for a general covariant two-tensor.
This allows the tensor to be the actual metric velocity.
-/

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

universe u uE uH

namespace RicciFlow.Geometry.Metric

open scoped _root_.Manifold ContDiff _root_.Topology
open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem normSquare_nonneg
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    0 ≤ Tensor0SBundle.normSq0S (I := I) g x s A := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) g x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h := metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h i j
  rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv A]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Module.Finite ℝ E] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [IsManifold I 1 M] [I.Boundaryless] [IsManifold I 2 M]
    [SigmaCompactSpace M] in
/-- The fixed derivative norm is the tensor Hilbert norm of the same derivative. -/
theorem metricDerivativeNorm_eq
    [Module.Finite ℝ E]
    (h gRef : SmoothRiemannianMetric I M) (N : Nat) (x : M) :
    metricCovDerivNorm (I := I) N h gRef x =
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
        (iterCov (I := I) gRef 2
          (Tensor0SBundle.metricTensorField (I := I) h) N x)) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) gRef x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) gRef x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i j
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h' i j
  exact metricCovDerivNorm_eq_iterCov (I := I) h gRef N basis hinv

private noncomputable def lowerMetricJetBound (N : Nat) (Cg : Nat → Real) : Real :=
  ∑ j ∈ Finset.range N, 2 ^ (2 + j) * max (Cg j) 0

private noncomputable def inverseComponentBound (d : Nat) (Bmax : Real) : Real :=
  Real.sqrt d * (2 * Bmax)

private noncomputable def tensorComponentBound (N : Nat) (Bmax tensorBound : Real) : Real :=
  2 ^ (2 + N) * Bmax ^ (2 + N) * tensorBound

private noncomputable def connectionCoefficient
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  inverseContractionAffineRecurrenceConstant (inverseComponentBound d Bmax) (3 / 2)
    (lowerMetricJetBound N Cg) c

private noncomputable def connectionDerivativeBound
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  connectionCoefficient d N Bmax Cg c * (1 + lowerMetricJetBound N Cg)

private noncomputable def comparisonCoefficients
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (tensorBound : Real) : Real × Real :=
  aNConst 2 N (connectionDerivativeBound d N Bmax Cg)
    (connectionCoefficient d N Bmax Cg (N - 1)) (tensorComponentBound N Bmax tensorBound)

private noncomputable def frameConstant (d : Nat) : Real :=
  (3 / 2) * ((d : Real) + 1)

private theorem lowerMetricJetBound_nonneg (N : Nat) (Cg : Nat → Real) :
    0 ≤ lowerMetricJetBound N Cg := by
  exact Finset.sum_nonneg fun j _ => by positivity

private theorem tensorComponentBound_nonneg
    {N : Nat} {Bmax tensorBound : Real} (hBmax1 : 1 ≤ Bmax) (htensorBound0 : 0 ≤ tensorBound) :
    0 ≤ tensorComponentBound N Bmax tensorBound := by
  unfold tensorComponentBound
  positivity

private theorem connectionCoefficient_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ connectionCoefficient d N Bmax Cg c :=
  inverse_contraction_affine_recurrence_constant_nonneg _ _ _ _

private theorem connectionDerivativeBound_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ connectionDerivativeBound d N Bmax Cg c := by
  exact mul_nonneg (connectionCoefficient_nonneg d N Bmax Cg c)
    (by linarith [lowerMetricJetBound_nonneg N Cg])

private theorem comparisonCoefficients_fst_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (tensorBound : Real)
    (hBmax1 : 1 ≤ Bmax) (htensorBound0 : 0 ≤ tensorBound) :
    0 ≤ (comparisonCoefficients d N Bmax Cg tensorBound).1 :=
  aNConst_fst_nonneg (fun c => connectionDerivativeBound_nonneg d N Bmax Cg c)
    (connectionCoefficient_nonneg d N Bmax Cg (N - 1))
    (tensorComponentBound_nonneg hBmax1 htensorBound0)

private theorem comparisonCoefficients_snd_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (tensorBound : Real)
    (hBmax1 : 1 ≤ Bmax) (htensorBound0 : 0 ≤ tensorBound) :
    0 ≤ (comparisonCoefficients d N Bmax Cg tensorBound).2 :=
  aNConst_snd_nonneg (fun c => connectionDerivativeBound_nonneg d N Bmax Cg c)
    (connectionCoefficient_nonneg d N Bmax Cg (N - 1))
    (tensorComponentBound_nonneg hBmax1 htensorBound0)

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem localFixedDerivativeBound
    [Module.Finite ℝ E]
    (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 2)
    (gRef : SmoothRiemannianMetric I M)
    (e₀ : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e₀]
    (basisE : Module.Basis (Fin (Module.finrank Real E)) Real E)
    {w : Set M} (hwopen : IsOpen w) (hwsub : w ⊆ e₀.baseSet)
    (eps : Real) (heps0 : 0 ≤ eps)
    (hepsSm : (Fintype.card (Fin (Module.finrank Real E)) : Real) * eps ≤ 1 / 2)
    (hGnear : ∀ z ∈ w, ∀ i j : Fin (Module.finrank Real E),
      |gramE (I := I) e₀ gRef basisE z i j - (if i = j then 1 else 0)| ≤ eps)
    (hFwd : ∀ z, ∀ hz : z ∈ e₀.baseSet, z ∈ w →
      ∀ (s : ℕ) (A : Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) s z),
        (∑ I0 : Fin s → Fin (Module.finrank Real E),
          Tensor0SBundle.component0S (I := I)
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).toBasisAt hz) A I0 ^ 2) ≤
          2 ^ s * Tensor0SBundle.normSq0S (I := I) gRef z s A)
    (N : ℕ) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : ℕ → Real)
    (tensorBound : Real) (htensorBound0 : 0 ≤ tensorBound) :
      ∀ g : SmoothRiemannianMetric I M,
        (∀ z ∈ w, ∀ v : TangentSpace I z,
          Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
          Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
          gRef.inner z v v ≤ Bmax * g.inner z v v) →
        (∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j < N →
          metricCovDerivNorm (I := I) j g gRef z ≤ Cg j) →
        (∀ z ∈ w, ∀ s : ℕ, s ≤ N →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
            (iterCov (I := I) g 2
              T s z)) ≤ tensorBound) →
        ∀ x ∈ w,
          compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                T
                (fun a y' => e₀.localFrame basisE a y')) N x) ≤
            (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
              compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I) (metricTensorField (I := I) g)
                (fun a y' => e₀.localFrame basisE a y')) N x) +
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2 := by
  classical
  have hBmax0 : (0 : Real) < Bmax := lt_of_lt_of_le one_pos hBmax1
  have hKg0 : 0 ≤ lowerMetricJetBound N Cg := lowerMetricJetBound_nonneg N Cg
  have htensorBoundC0 : 0 ≤ tensorComponentBound N Bmax tensorBound :=
    tensorComponentBound_nonneg hBmax1 htensorBound0
  have hCLb := fun c : ℕ => connection_difference_component_bound_in_frame (I := I) hwopen gRef
    (fun a y' => e₀.localFrame basisE a y')
    ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub)
    (fun d => (frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    (inverseComponentBound (Module.finrank Real E) Bmax) (lowerMetricJetBound N Cg) c
  have hCL0 := fun c : ℕ =>
    connectionCoefficient_nonneg (Module.finrank Real E) N Bmax Cg c
  have haN := aN_component_bound (r₀ := 2) (rg := 2) (I := I) hwopen
    (fun a y' => e₀.localFrame basisE a y')
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnectionOfMetric (I := I) gRef)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    (fun d => (frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    N hN (connectionDerivativeBound (Module.finrank Real E) N Bmax Cg)
    (fun c => connectionDerivativeBound_nonneg (Module.finrank Real E) N Bmax Cg c)
    (connectionCoefficient (Module.finrank Real E) N Bmax Cg (N - 1))
    (tensorComponentBound N Bmax tensorBound) htensorBoundC0
  intro g hequivW hmcd hTensorPt x hx
  have hchrGw : ∀ d i j : Fin (Module.finrank Real E), ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (leviCivitaConnectionOfMetric (I := I) g)
        (fun a y'' => e₀.localFrame basisE a y'')
        ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y d i j) w :=
    fun d i j => ((lcChrist_e_mdiffOn e₀ g basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) g)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j)
  have hgsmW := fun k => (gCompField_mdiffOn e₀ g basisE k).mono hwsub
  have hTensorSmooth := fun k => (tensorComp_mdiffOn e₀ T basisE k).mono hwsub
  have hGinvW : ∀ z ∈ w, compL2 (ginvCompField (I := I) e₀ g basisE z) ≤
      inverseComponentBound (Module.finrank Real E) Bmax := by
    intro z hz
    simpa only [inverseComponentBound, Fintype.card_fin] using
      movingGinv_le (I := I) e₀ g gRef basisE Bmax hBmax0
        (fun v => (hequivW z hz v).1) eps heps0 hepsSm (fun i j => hGnear z hz i j)
  have hinvW : ∀ z ∈ w, ∀ c e : Fin (Module.finrank Real E),
      (∑ l, frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y') z
          (Fin.snoc (fun _ : Fin 1 => l) c) *
        ginvCompField (I := I) e₀ g basisE z (Fin.snoc (fun _ : Fin 1 => e) l)) =
      if c = e then 1 else 0 :=
    fun z hz c e => ginv_hinv (I := I) e₀ g basisE (hwsub hz) c e
  have hgB : ∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) j z) ≤ lowerMetricJetBound N Cg := by
    intro z hz j h1 hjN
    have htow := compL2_tower_le (I := I) gRef gRef
      (Tensor0SBundle.metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s A => hFwd z (hwsub hz) hz s A) j
    have hmc := metricDerivativeNorm_eq (I := I) g gRef j z
    have hcg := hmcd z hz j h1 (by omega)
    have hKgterm : (2 : Real) ^ (2 + j) * max (Cg j) 0 ≤ lowerMetricJetBound N Cg := by
      rw [lowerMetricJetBound]
      exact Finset.single_le_sum
        (f := fun j' => (2 : Real) ^ (2 + j') * max (Cg j') 0)
        (fun j' _ => by positivity) (Finset.mem_range.mpr (by omega))
    have h2p : (0 : Real) ≤ 2 ^ (2 + j) := by positivity
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I) (metricTensorField (I := I) g)
            (fun a y' => e₀.localFrame basisE a y')) j z)
        ≤ 2 ^ (2 + j) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + j)
            (iterCov (I := I) gRef 2
              (Tensor0SBundle.metricTensorField (I := I) g) j z)) := htow
      _ = 2 ^ (2 + j) * metricCovDerivNorm (I := I) j g gRef z := by rw [hmc]
      _ ≤ 2 ^ (2 + j) * max (Cg j) 0 :=
          mul_le_mul_of_nonneg_left (le_trans hcg (le_max_left _ _)) h2p
      _ ≤ lowerMetricJetBound N Cg := hKgterm
  have hDlow : ∀ c : ℕ, c < N - 1 → ∀ z ∈ w,
      compL2 (iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) c z) ≤
      connectionDerivativeBound (Module.finrank Real E) N Bmax Cg c := by
    intro c hc z hz
    have h := hCLb c g hchrGw hgsmW (ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 (by omega)) z hz
    have hg := hgB z hz (c + 1) (by omega) (by omega)
    have hnn : (0 : Real) ≤ compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) (c + 1) z) := compL2_nonneg _
    rw [connectionDerivativeBound, connectionCoefficient]
    exact h.trans
      (mul_le_mul_of_nonneg_left (by nlinarith [hg]) (hCL0 c))
  have hDtop : ∀ z ∈ w,
      compL2 (iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) (N - 1) z) ≤
      connectionCoefficient (Module.finrank Real E) N Bmax Cg (N - 1) *
        (1 + compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) N z)) := by
    intro z hz
    have h := hCLb (N - 1) g hchrGw hgsmW (ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 h2) z hz
    rw [show N - 1 + 1 = N from by omega] at h
    simpa only [connectionCoefficient] using h
  have hTensorComp : ∀ z ∈ w, ∀ s : ℕ, s ≤ N →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) g)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I)
          T
          (fun a y' => e₀.localFrame basisE a y')) s z) ≤
        tensorComponentBound N Bmax tensorBound := by
    intro z hz s hsN
    have htow := compL2_tower_le (I := I) g gRef
      T
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s' A => hFwd z (hwsub hz) hz s' A) s
    have hswap := (Tensor0SBundle.normSq0S_le_of_metric_equiv (I := I) g gRef z (2 + s)
      hBmax1 (fun v => ⟨(hequivW z hz v).2.1, (hequivW z hz v).2.2⟩)
      (iterCov (I := I) g 2
        T s z)).2
    rw [zpow_natCast] at hswap
    have hnn := normSquare_nonneg (I := I) g z (2 + s)
      (iterCov (I := I) g 2
        T s z)
    have hsqv := hTensorPt z hz s hsN
    have hval : Tensor0SBundle.normSq0S (I := I) g z (2 + s)
        (iterCov (I := I) g 2
          T s z) ≤ tensorBound ^ 2 := by
      calc Tensor0SBundle.normSq0S (I := I) g z (2 + s)
            (iterCov (I := I) g 2
              T s z)
          = Real.sqrt (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
              (iterCov (I := I) g 2
                T s z)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ tensorBound ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqv 2
    have hBp : (0 : Real) ≤ Bmax ^ (2 + s) := by positivity
    have hgRefBound : Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
        (iterCov (I := I) g 2
          T s z) ≤ Bmax ^ (2 + s) * tensorBound ^ 2 :=
      le_trans hswap (mul_le_mul_of_nonneg_left hval hBp)
    have hsqrtBound : Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
        (iterCov (I := I) g 2
          T s z)) ≤ Bmax ^ (2 + s) * tensorBound := by
      calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
            (iterCov (I := I) g 2
              T s z))
          ≤ Real.sqrt (Bmax ^ (2 + s) * tensorBound ^ 2) := Real.sqrt_le_sqrt hgRefBound
        _ = Real.sqrt (Bmax ^ (2 + s)) * Real.sqrt (tensorBound ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (Bmax ^ (2 + s)) * tensorBound := by
            rw [Real.sqrt_sq htensorBound0]
        _ ≤ Bmax ^ (2 + s) * tensorBound := by
            refine mul_le_mul_of_nonneg_right ?_ htensorBound0
            have h2 : (Bmax ^ (2 + s)) ≤ (Bmax ^ (2 + s)) ^ 2 := by
              have h1 : (1 : Real) ≤ Bmax ^ (2 + s) := one_le_pow₀ hBmax1
              nlinarith
            calc Real.sqrt (Bmax ^ (2 + s))
                ≤ Real.sqrt ((Bmax ^ (2 + s)) ^ 2) := Real.sqrt_le_sqrt h2
              _ = Bmax ^ (2 + s) := Real.sqrt_sq (by positivity)
    have h2mono : (2 : Real) ^ (2 + s) ≤ 2 ^ (2 + N) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hBmono : Bmax ^ (2 + s) ≤ Bmax ^ (2 + N) :=
      pow_le_pow_right₀ hBmax1 (by omega)
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I)
            T
            (fun a y' => e₀.localFrame basisE a y')) s z)
        ≤ 2 ^ (2 + s) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
            (iterCov (I := I) g 2
              T s z)) := htow
      _ ≤ 2 ^ (2 + s) * (Bmax ^ (2 + s) * tensorBound) :=
          mul_le_mul_of_nonneg_left hsqrtBound (by positivity)
      _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * tensorBound) := by
          have hb : Bmax ^ (2 + s) * tensorBound ≤ Bmax ^ (2 + N) * tensorBound :=
            mul_le_mul_of_nonneg_right hBmono htensorBound0
          have hnn2 : (0 : Real) ≤ Bmax ^ (2 + s) * tensorBound := by positivity
          calc (2 : Real) ^ (2 + s) * (Bmax ^ (2 + s) * tensorBound)
              ≤ 2 ^ (2 + N) * (Bmax ^ (2 + s) * tensorBound) :=
                mul_le_mul_of_nonneg_right h2mono hnn2
            _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * tensorBound) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
      _ = tensorComponentBound N Bmax tensorBound := by rw [tensorComponentBound]; ring
  exact haN
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnectionOfMetric (I := I) g)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    hchrGw
    (frameComp0S (I := I)
      T
      (fun a y' => e₀.localFrame basisE a y'))
    hTensorSmooth hDlow
    (frameComp0S (I := I) (metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y'))
    hDtop hTensorComp x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fixedDerivativeEstimate
    [Module.Finite ℝ E]
    (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 2)
    {U : Set M} (hU : IsOpen U)
    (gRef g : SmoothRiemannianMetric I M)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat → Real)
    (tensorBound : Real) (htensorBound0 : 0 ≤ tensorBound)
    (hequiv : MetricUniformEquivalentOn (I := I) U gRef g Bmax)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N → ∀ x ∈ U,
      metricCovDerivNorm (I := I) r g gRef x ≤ Cg r)
    (hTensor : ∀ s : Nat, s ≤ N → ∀ x ∈ U,
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g x (2 + s)
          (iterCov (I := I) g 2 T s x)) ≤ tensorBound) :
    ∀ x ∈ U,
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
          (iterCov (I := I) gRef 2 T N x)) ≤
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).slope *
            metricCovDerivNorm (I := I) N g gRef x +
          (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).offset := by
  classical
  intro x hxU
  obtain ⟨basisE, u', eps, hopen, hxu, hsubB, heps0, hepsSm, hGnear,
      _hON, hFwd, hRev⟩ := exists_goodFrame_compBound (I := I) gRef x
  have hwopen : IsOpen (u' ∩ U) := hopen.inter hU
  have hxw : x ∈ u' ∩ U := ⟨hxu, hxU⟩
  have hwsub : u' ∩ U ⊆
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    Set.inter_subset_left.trans hsubB
  have hequivSymm := metricUniformEquivalentOn_symm (I := I) hequiv
  have hpack : ∀ z ∈ u' ∩ U, ∀ v : TangentSpace I z,
      Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
      Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
      gRef.inner z v v ≤ Bmax * g.inner z v v := by
    intro z hz v
    exact ⟨(hequiv.2 z hz.2 v).1, (hequivSymm.2 z hz.2 v).1,
      (hequivSymm.2 z hz.2 v).2⟩
  have hmcdW : ∀ z ∈ u' ∩ U, ∀ j : Nat, 1 ≤ j → j < N →
      metricCovDerivNorm (I := I) j g gRef z ≤ Cg j :=
    fun z hz j h1 hj => hBprev j h1 hj z hz.2
  have hTensorW : ∀ z ∈ u' ∩ U, ∀ s : Nat, s ≤ N →
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
          (iterCov (I := I) g 2
            T s z)) ≤ tensorBound := by
    intro z hz s hs
    exact hTensor s hs z hz.2
  have hAN := localFixedDerivativeBound (I := I) T gRef
    (trivializationAt E (TangentSpace I : M → Type _) x) basisE
    hwopen hwsub eps heps0 hepsSm
    (fun z hz i j => hGnear z hz.1 i j)
    (fun z hz hzw s A => hFwd z hz hzw.1 s A)
    N hN Bmax hBmax1 Cg tensorBound htensorBound0 g hpack hmcdW hTensorW x hxw
  have hxbase : x ∈
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    hsubB hxu
  have hCu1 : (1 : Real) ≤ frameConstant (Module.finrank Real E) := by
    unfold frameConstant
    have hd0 : (0 : Real) ≤ Module.finrank Real E := Nat.cast_nonneg _
    nlinarith
  have hCuP0 : (0 : Real) ≤ frameConstant (Module.finrank Real E) ^ (2 + N) := by
    positivity
  have hframeBase :=
    (trivializationAt E (TangentSpace I : M → Type _) x)
      |>.isLocalFrameOn_localFrame_baseSet I 1 basisE
  have hframeW := hframeBase.mono hwsub
  have hLHS := sqrt_tower_le_compL2 (I := I) gRef
    T
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    hframeW
    hwopen hxw (frameConstant (Module.finrank Real E)) hCu1
    (fun s A => by
      have hsum :
          (∑ I0, Tensor0SBundle.component0S (I := I)
            (hframeW.toBasisAt hxw) A I0 ^ 2) =
            ∑ I0, Tensor0SBundle.component0S (I := I)
              (hframeBase.toBasisAt hxbase) A I0 ^ 2 := by
        apply Finset.sum_congr rfl
        intro I0 _
        congr 1
      rw [frameConstant, hsum]
      simpa only [Fintype.card_fin] using hRev x hxbase hxu s A) N
  have hRHS := compL2_tower_le (I := I) gRef gRef
    (Tensor0SBundle.metricTensorField (I := I) g)
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
      I 1 basisE).mono hwsub)
    hwopen hxw (fun s A => hFwd x hxbase hxu s A) N
  have hmc := metricDerivativeNorm_eq (I := I) g gRef N x
  have hComp0 :
      0 ≤ (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 :=
    comparisonCoefficients_fst_nonneg (Module.finrank Real E) N Bmax Cg tensorBound
      hBmax1 htensorBound0
  calc
    Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
          (iterCov (I := I) gRef 2 T N x))
        ≤ frameConstant (Module.finrank Real E) ^ (2 + N) *
            compL2 (iterCovComp (I := I)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                (((trivializationAt E
                  (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                    I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                T
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) := hLHS
    _ ≤ frameConstant (Module.finrank Real E) ^ (2 + N) *
          ((comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
              compL2 (iterCovComp (I := I)
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')
                (fun y' => christoffelSymbolInFrame
                  (leviCivitaConnectionOfMetric (I := I) gRef)
                  (fun a y'' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                  (((trivializationAt E
                    (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                      I 1 basisE).mono hwsub) y')
                (frameComp0S (I := I) (metricTensorField (I := I) g)
                  (fun a y' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) +
            (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2) :=
      mul_le_mul_of_nonneg_left hAN hCuP0
    _ ≤ frameConstant (Module.finrank Real E) ^ (2 + N) *
          ((comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
              (2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x) +
            (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2) := by
      refine mul_le_mul_of_nonneg_left ?_ hCuP0
      refine add_le_add ?_ le_rfl
      refine mul_le_mul_of_nonneg_left ?_ hComp0
      calc
        compL2 (iterCovComp (I := I)
            (fun a y' => (trivializationAt E
              (TangentSpace I : M → Type _) x).localFrame basisE a y')
            (fun y' => christoffelSymbolInFrame
              (leviCivitaConnectionOfMetric (I := I) gRef)
              (fun a y'' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y'')
              (((trivializationAt E
                (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                  I 1 basisE).mono hwsub) y')
            (frameComp0S (I := I) (metricTensorField (I := I) g)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x)
            ≤ 2 ^ (2 + N) *
                Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
                  (iterCov (I := I) gRef 2
                    (Tensor0SBundle.metricTensorField (I := I) g) N x)) := hRHS
        _ = 2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x := by
          rw [hmc]
    _ = (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).slope *
          metricCovDerivNorm (I := I) N g gRef x +
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).offset := by
      change
        frameConstant (Module.finrank Real E) ^ (2 + N) *
            ((comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
                (2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x) +
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2) =
          (frameConstant (Module.finrank Real E) ^ (2 + N) *
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
                2 ^ (2 + N)) *
              metricCovDerivNorm (I := I) N g gRef x +
            frameConstant (Module.finrank Real E) ^ (2 + N) *
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2
      ring


omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
/-- Suppose two metrics are uniformly equivalent and all fixed derivatives of
the moving metric strictly below order N are bounded. A bound Q for the tensor
and its first N moving covariant derivatives then gives a bound proportional to
Q times one plus the highest fixed derivative of the moving metric. The constant
is independent of the tensor, the moving metric, the point, and Q. -/
theorem exists_fixed_derivative_affine_bound [Module.Finite ℝ E]
    (ref : SmoothRiemannianMetric I M) (N : ℕ) (hN : 1 ≤ N)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (lower : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : SmoothRiemannianMetric I M)
      (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 2) (Q : ℝ), 0 < Q →
      MetricUniformEquivalentOn (I := I) Set.univ ref g Λ →
      (∀ j, 1 ≤ j → j < N → ∀ y, metricCovDerivNorm (I := I) j g ref y ≤ lower j) →
      (∀ j ≤ N, ∀ y, Real.sqrt (normSq0S g y (2 + j) (iterCov g 2 T j y)) ≤ Q) →
      ∀ x, Real.sqrt (normSq0S ref x (2 + N) (iterCov ref 2 T N x)) ≤
        (C * Q) * (1 + metricCovDerivNorm (I := I) N g ref x) := by
  let c := ricTowerCoeffs (Module.finrank ℝ E) N Λ lower 1
  obtain ⟨hs, ho⟩ := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ lower 1 hΛ zero_le_one
  refine ⟨c.slope + c.offset, add_nonneg hs ho, ?_⟩
  intro g T Q hQ heq hl hT x
  have hnorm (g' : SmoothRiemannianMetric I M) (j : ℕ) (y : M) :
      Real.sqrt (normSq0S g' y (2 + j) (iterCov g' 2 (Q⁻¹ • T) j y)) =
        Q⁻¹ * Real.sqrt (normSq0S g' y (2 + j) (iterCov g' 2 T j y)) := by
    rw [DifferentialGeometry.Geometry.Tensor.iterCov_smul]
    change Real.sqrt (normSq0S g' y (2 + j) (Q⁻¹ • (iterCov g' 2 T j y))) = _
    rw [sqrt_normSq0S_smul]
    simp only [abs_of_pos (inv_pos.mpr hQ)]
  have h := fixedDerivativeEstimate (Q⁻¹ • T) isOpen_univ ref g N hN Λ hΛ lower 1 zero_le_one
    heq (fun j hj hlt y _ => hl j hj hlt y)
    (fun j hj y _ => by
      rw [hnorm]
      exact (mul_le_mul_of_nonneg_left (hT j hj y) (inv_pos.mpr hQ).le).trans_eq
        (inv_mul_cancel₀ hQ.ne')) x (Set.mem_univ x)
  rw [hnorm] at h
  let A := Real.sqrt (normSq0S ref x (2 + N) (iterCov ref 2 T N x))
  let X := metricCovDerivNorm (I := I) N g ref x
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  change Q⁻¹ * A ≤ c.slope * X + c.offset at h
  have h' := mul_le_mul_of_nonneg_left h hQ.le
  rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul] at h'
  calc A ≤ Q * (c.slope * X + c.offset) := h'
       _ ≤ (c.slope + c.offset) * Q * (1 + X) := by
          have hs' : 0 ≤ c.slope := hs
          have ho' : 0 ≤ c.offset := ho
          nlinarith only [mul_nonneg hQ.le hs', mul_nonneg (mul_nonneg hQ.le ho') hX]


end RicciFlow.Geometry.Metric

end

end

section

/-! # Integrable bounds for every fixed derivative of a moving metric

The derivative of the metric in time commutes with a fixed spatial connection.
The connection comparison bounds this derivative linearly in the highest fixed
metric derivative and the speed in the moving metric. Integrating the logarithm
of its squared norm plus one closes the induction.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology _root_.Manifold ContDiff Interval BigOperators RealInnerProductSpace

/-- An integrable coefficient in a linear growth estimate controls a trajectory
starting at zero, with no differentiability assumption on the coefficient. -/
private theorem norm_bound_of_integrable_growth {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f d : ℝ → F) (q : ℝ → ℝ) (hq : IntegrableOn q (Ioi 0))
    (hn : ∀ t ≥ 0, 0 ≤ q t) (hd : ∀ t ≥ 0, HasDerivAt f (d t) t)
    (hb : ∀ t ≥ 0, ‖d t‖ ≤ q t * (1 + ‖f t‖)) (h0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ Real.exp (4 * (∫ r in Ioi 0, q r)) := by
  let W (s : ℝ) := 1 + ‖f s‖ ^ 2
  let D (s : ℝ) := 2 * ⟪f s, d s⟫ / W s
  have hW (s : ℝ) : 0 < W s := by dsimp only [W]; positivity
  have hD (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun r => Real.log (W r)) (D s) s := by
    exact ((hd s hs).norm_sq.const_add 1).log (hW s).ne'
  have hDb (s : ℝ) (hs : 0 ≤ s) : |D s| ≤ 4 * q s := by
    have habs : |D s| = 2 * |⟪f s, d s⟫| / W s := by
      simp [D, abs_div, abs_mul, abs_of_pos (hW s)]
    rw [habs]
    apply (div_le_iff₀ (hW s)).mpr
    have h := (abs_real_inner_le_norm (f s) (d s)).trans
      (mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _))
    have hf : ‖f s‖ ≤ 1 + ‖f s‖ ^ 2 := by nlinarith only [sq_nonneg (‖f s‖ - 1)]
    dsimp only [W]
    nlinarith only [h, mul_le_mul_of_nonneg_left hf (hn s hs), hn s hs]
  have hI : IntervalIntegrable q volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hq.mono_set Ioc_subset_Ioi_self)
  have hlog : |Real.log (W t) - Real.log (W 0)| ≤ ∫ r in 0..t, 4 * q r := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht
      (fun s hs => (hD s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hD s hs.1.le).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall (fun s hs => ?_)) (hI.const_mul _)
    rw [(hD s hs.1.le).deriv, Real.norm_eq_abs]
    exact hDb s hs.1.le
  have hsum := intervalIntegral.integral_interval_add_Ioi hq (hq.mono_set (Ioi_subset_Ioi ht))
  have htail : 0 ≤ ∫ r in Ioi t, q r := setIntegral_nonneg measurableSet_Ioi
    (fun s hs => hn s (ht.trans hs.le))
  rw [intervalIntegral.integral_const_mul, show W 0 = 1 by simp [W, h0], Real.log_one,
    sub_zero, abs_le] at hlog
  have hlog' : Real.log (W t) ≤ 4 * (∫ r in Ioi 0, q r) := by linarith only [hlog.2, hsum, htail]
  calc ‖f t‖ ≤ W t := by dsimp only [W]; nlinarith only [sq_nonneg (‖f t‖ - 1)]
       _ = Real.exp (Real.log (W t)) := (Real.exp_log (hW t)).symm
       _ ≤ _ := Real.exp_le_exp.mpr hlog'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- On a fixed reference connection, actual time differentiation commutes with
each iterated covariant derivative of the metric tensor. -/
theorem IsMetricVelocity.fixed_jet_hasDerivAt
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (ref : SmoothRiemannianMetric I M) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : M)
    (slots : Fin (2 + m) → TangentSpace I x) :
    HasDerivAt (fun r => iterCov ref 2 (metricTensorField (g r)) m x slots)
      (iterCov ref 2 (v t) m x slots) t := by
  let G (s : ℝ) := metricTensorField (g s)
  have hbase (s : ℝ) (hs : s ∈ Ici 0) (y : M) (w : Fin 2 → TangentSpace I y) :
      HasDerivWithinAt (fun r => G r y w) (v s y w) univ s := by
    have heq : vec2 (I := I) (w 0) (w 1) = w := by funext i; fin_cases i <;> simp [vec2]
    simpa only [G, metricTensorField_apply, heq] using (hv s hs y (w 0) (w 1)).hasDerivWithinAt
  have hS (s : ℝ) (hs : s ∈ Ici 0) (y : M) {k : ℕ}
      (Y : Fin (k + 2) → ContMDiffSection I E ∞ (TangentSpace I)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => covDerivOfField ref (G p.1) k p.2 (fun j => Y j p.2)) (s, y) := by
    apply (covDerivOfField_eval_contMDiffAt (I := I) ref G (t := s) (x := y) ?_ k Y).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    intro Z
    simpa only [G, metricTensorField_apply] using hg.pairSmoothAt (x := y) (hreg s hs) Z
  have hspace (T : Tensor0SField (I := I) (M := M) ∞ 2) (k : ℕ)
      (Y : Fin (k + 2) → ContMDiffSection I E ∞ (TangentSpace I)) (y : M) :
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun z => covDerivOfField ref T k z (fun j => Y j z)) y :=
    (covDerivOfField_eval_smoothAt (I := I) ref T
      (fun Z => tensor0SField_eval_smooth_slots_contMDiffAt T Z y) k Y).mdifferentiableAt (by simp)
  have hswap := covDerivOfField_swapRegularity (I := I) ref G v univ (Ici 0) (subset_univ _)
    (fun _ => univ_mem) m hbase (fun k _ Y s hs y => hS s hs y Y)
    (fun k _ Y s _ y => hspace (G s) k Y y) (fun k _ Y s _ y => hspace (v s) k Y y)
  have h := covDerivOfField_eval_hasDerivWithinAt (I := I) ref G v univ (Ici 0) m hbase hswap
    m le_rfl t ht x (slots ∘ (acEquiv m).symm)
  simp only [covDerivOfField_eq_iterCov, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, Function.comp_def, Equiv.symm_apply_apply,
    hasDerivWithinAt_univ] at h
  exact h


/-- A bound on each intrinsic Hilbert norm of the actual velocity, including
order zero, uniform in space. Each order may use its own function of time. -/
def HasMovingVelocityBounds (g : ℝ → SmoothRiemannianMetric I M)
    (v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2) (a : ℕ → ℝ → ℝ) : Prop :=
  ∀ m t, 0 ≤ t → ∀ x,
    Real.sqrt (normSq0S (g t) x (2 + m) (iterCov (g t) 2 (v t) m x)) ≤ a m t

omit [I.Boundaryless] in
/-- The tensor Hilbert norm in order zero controls the relative speed on a
pair of arbitrary vectors. -/
theorem HasMovingVelocityBounds.relative
    {g : ℝ → SmoothRiemannianMetric I M} {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2}
    {a : ℕ → ℝ → ℝ} (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v) :
    HasRelativeMetricSpeedBound g (a 0) := by
  intro t ht x u w
  refine ⟨_, (hv t ht x u w).hasDerivWithinAt, ?_⟩
  have he := abs_apply_le_norm0S (g t) x 2 (v t x) (vec2 u w)
  have h0 := h 0 t ht x
  change Real.sqrt (normSq0S (g t) x 2 (v t x)) ≤ a 0 t at h0
  simp only [Fin.prod_univ_two, vec2] at he
  exact he.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private theorem exists_order_envelope (a : ℕ → ℝ → ℝ)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) (m : ℕ) :
    ∃ q : ℝ → ℝ, IntegrableOn q (Ioi 0) ∧ (∀ t ≥ 0, 0 < q t) ∧
      ∀ j ≤ m, ∀ t ≥ 0, a j t ≤ q t := by
  let S (t : ℝ) := ∑ j ∈ Finset.range (m + 1), a j t
  refine ⟨fun t => Real.exp (-t) + S t,
    (integrableOn_exp_neg_Ioi 0).add (integrable_finsetSum _ fun j _ => hi j), ?_, ?_⟩
  · intro t ht
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (Finset.sum_nonneg fun j _ => hn j t ht)
  · intro j hj t ht
    have hs : a j t ≤ S t := Finset.single_le_sum (fun k _ => hn k t ht)
      (Finset.mem_range.mpr (by omega : j < m + 1))
    linarith only [hs, Real.exp_pos (-t)]

private noncomputable def fixedComponents (ref : SmoothRiemannianMetric I M)
    (x : M) (m : ℕ) (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x)))
      ℝ (TangentSpace I x)) (T : Tensor0SField (I := I) (M := M) ∞ 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (2 + m) → Fin (Module.finrank ℝ (TangentSpace I x)) => ℝ)).symm
    (fun i => (iterCov ref 2 T m x) (fun j => basis (i j)))

omit [I.Boundaryless] in
private theorem fixedComponents_norm (ref : SmoothRiemannianMetric I M)
    (x : M) (m : ℕ) (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x)))
      ℝ (TangentSpace I x)) (hinv : MetricInverseInBasis ref x basis identityInvMetric)
    (T : Tensor0SField (I := I) (M := M) ∞ 2) :
    ‖fixedComponents ref x m basis T‖ =
      Real.sqrt (normSq0S ref x (2 + m) (iterCov ref 2 T m x)) := by
  classical
  rw [EuclideanSpace.norm_eq, normSq0S_identity_eq_sum_sq ref x (2 + m) basis hinv]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [fixedComponents, PiLp.continuousLinearEquiv_symm_apply, Real.norm_eq_abs, sq_abs,
    component0S_apply]

private theorem fixedComponents_hasDerivAt
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (ref : SmoothRiemannianMetric I M) (x : M) (m : ℕ)
    (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun r => fixedComponents ref x m basis (metricTensorField (g r)))
      (fixedComponents ref x m basis (v s)) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (2 + m) → Fin (Module.finrank ℝ (TangentSpace I x)) => ℝ)
  apply e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  exact hv.fixed_jet_hasDerivAt hg hreg ref m hs x (fun j => basis (i j))

private theorem fixed_metric_derivative_bound
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (m : ℕ) (hm : 0 < m) (q : ℝ → ℝ) (hi : IntegrableOn q (Ioi 0))
    (hn : ∀ t ≥ 0, 0 ≤ q t)
    (hb : ∀ t ≥ 0, ∀ x, Real.sqrt (normSq0S (g 0) x (2 + m)
      (iterCov (g 0) 2 (v t) m x)) ≤ q t * (1 + metricCovDerivNorm m (g t) (g 0) x)) :
    ∀ t ≥ 0, ∀ x, metricCovDerivNorm m (g t) (g 0) x ≤ Real.exp (4 * ∫ r in Ioi 0, q r) := by
  classical
  intro t ht x
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (g 0) x
  have hinv : MetricInverseInBasis (g 0) x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := metricInverseInBasis_of_orthonormal (g 0) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  let F (s : ℝ) := fixedComponents (g 0) x m basis (metricTensorField (g s))
  let V (s : ℝ) := fixedComponents (g 0) x m basis (v s)
  have hF (s : ℝ) : ‖F s‖ = metricCovDerivNorm m (g s) (g 0) x :=
    (fixedComponents_norm (g 0) x m basis hinv _).trans (metricDerivativeNorm_eq _ _ m x).symm
  have hF0 : F 0 = 0 := by
    apply norm_eq_zero.mp
    rw [hF, show m = (m - 1) + 1 by omega, covNorm_self_succ]
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F (V s) s :=
    fixedComponents_hasDerivAt hv hg hreg (g 0) x m basis hs
  rw [← hF]
  apply norm_bound_of_integrable_growth F V q hi hn hd _ hF0 ht
  intro s hs
  simpa only [V, fixedComponents_norm (g 0) x m basis hinv, hF] using hb s hs x

omit [I.Boundaryless] in
private theorem HasMovingVelocityBounds.equivalence
    {g : ℝ → SmoothRiemannianMetric I M} {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2}
    {a : ℕ → ℝ → ℝ} (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hi : IntegrableOn (a 0) (Ioi 0)) (hn : ∀ t ≥ 0, 0 ≤ a 0 t) :
    let C := Real.exp (∫ r in Ioi 0, a 0 r)
    1 ≤ C ∧ ∀ t ≥ 0, MetricUniformEquivalentOn univ (g 0) (g t) C ∧
      MetricUniformEquivalentOn univ (g t) (g 0) C := by
  let C := Real.exp (∫ r in Ioi 0, a 0 r)
  have hC : 1 ≤ C := Real.one_le_exp (setIntegral_nonneg measurableSet_Ioi fun t ht => hn t ht.le)
  refine ⟨hC, fun t ht => ?_⟩
  have he : MetricUniformEquivalentOn univ (g 0) (g t) C := by
    refine ⟨hC, fun x _ u => ?_⟩
    simpa only [C, ← Real.exp_neg] using (h.relative hv).metric_equivalence hi hn ht x u
  refine ⟨he, hC, fun x _ u => ?_⟩
  obtain ⟨hL, hU⟩ := he.2 x (mem_univ x) u
  have hp : 0 < C := zero_lt_one.trans_le hC
  exact ⟨(inv_mul_le_iff₀ hp).mpr hU, (inv_mul_le_iff₀ hp).mp hL⟩

/-- All fixed covariant derivatives of the evolving metric are uniformly
bounded in space and time. The bounds follow from the integrable moving
velocity derivatives and their actual time evolution. -/
theorem HasMovingVelocityBounds.exists_fixed_metric_bounds
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ L : ℝ, 0 ≤ L ∧ (1 ≤ m → ∀ t ≥ 0, ∀ x, metricCovDerivNorm m (g t) (g 0) x ≤ L) := by
  classical
  obtain ⟨hΛ, heq⟩ := h.equivalence hv (hi 0) (hn 0)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : 1 ≤ m
    · have hlow (j : ℕ) : ∃ L : ℝ, 0 ≤ L ∧
          (1 ≤ j → j < m → ∀ t ≥ 0, ∀ x, metricCovDerivNorm j (g t) (g 0) x ≤ L) := by
        by_cases hj : j < m
        · obtain ⟨L, hL, hB⟩ := ih j hj
          exact ⟨L, hL, fun hpos _ => hB hpos⟩
        · exact ⟨0, le_rfl, fun _ hlt => (hj hlt).elim⟩
      choose lower _ hlow using hlow
      obtain ⟨C, hC, hcomp⟩ := exists_fixed_derivative_affine_bound (g 0) m hm hΛ lower
      obtain ⟨q, hqi, hqn, hqa⟩ := exists_order_envelope a hi hn m
      refine ⟨_, (Real.exp_pos _).le, fun _ =>
        fixed_metric_derivative_bound hv hg hreg m hm (fun s => C * q s) (hqi.const_mul C)
          (fun s hs => mul_nonneg hC (hqn s hs).le) ?_⟩
      intro t ht
      exact hcomp (g t) (v t) (q t) (hqn t ht) (heq t ht).1
        (fun j hj hlt x => hlow j hj hlt t ht x)
        (fun j hj x => (h j t ht x).trans (hqa j hj t ht))
    · exact ⟨0, le_rfl, fun hpos => (hm hpos).elim⟩


/-- At each time a *single* bound Q for the first m moving derivatives of
the velocity controls its m-th fixed derivative, with a time-independent
factor. This preserves a common decay rate for orders up to m. -/
theorem HasMovingVelocityBounds.exists_fixed_velocity_factor
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ Q : ℝ, 0 < Q → (∀ j ≤ m, a j t ≤ Q) → ∀ x,
      Real.sqrt (normSq0S (g 0) x (2 + m) (iterCov (g 0) 2 (v t) m x)) ≤ B * Q := by
  classical
  choose L hL hmetric using h.exists_fixed_metric_bounds hv hg hreg hi hn
  let C := Real.exp (∫ r in Ioi 0, a 0 r)
  obtain ⟨hC, heq⟩ := h.equivalence hv (hi 0) (hn 0)
  intro m
  by_cases hm : 1 ≤ m
  · obtain ⟨B, hB, hcomp⟩ := exists_fixed_derivative_affine_bound (g 0) m hm hC L
    refine ⟨B * (1 + L m), mul_nonneg hB (by linarith only [hL m]), fun t ht Q hQ hqa x => ?_⟩
    have hb := hcomp (g t) (v t) Q hQ (heq t ht).1
      (fun j hj _ y => hmetric j hj t ht y) (fun j hj y => (h j t ht y).trans (hqa j hj)) x
    calc _ ≤ (B * Q) * (1 + metricCovDerivNorm m (g t) (g 0) x) := hb
         _ ≤ (B * Q) * (1 + L m) := mul_le_mul_of_nonneg_left
              (add_le_add_right (hmetric m hm t ht x) 1) (mul_nonneg hB hQ.le)
         _ = _ := by ring
  · have hm0 : m = 0 := by omega
    subst m
    refine ⟨C, (Real.exp_pos _).le, fun t ht Q _ hqa x => ?_⟩
    have hs := sqrt_normSq0S_le_of_metric_equiv (g t) (g 0) x 2 hC
      ((heq t ht).2.2 x (mem_univ x)) (v t x)
    have ha := h 0 t ht x
    change Real.sqrt (normSq0S (g t) x 2 (v t x)) ≤ a 0 t at ha
    change Real.sqrt (normSq0S (g 0) x 2 (v t x)) ≤ C * Q
    rw [Real.sqrt_sq (zero_le_one.trans hC)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (ha.trans (hqa 0 le_rfl)) (Real.exp_pos _).le)

/-- The actual velocity has integrable uniform bounds in all covariant
derivatives for the single connection of the initial metric. -/
theorem HasMovingVelocityBounds.exists_fixed_velocity_bounds
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧ (∀ t ≥ 0, 0 ≤ b t) ∧
      ∀ t ≥ 0, ∀ x, Real.sqrt (normSq0S (g 0) x (2 + m) (iterCov (g 0) 2 (v t) m x)) ≤ b t := by
  intro m
  obtain ⟨B, hB, hF⟩ := h.exists_fixed_velocity_factor hv hg hreg hi hn m
  obtain ⟨q, hqi, hqp, hqa⟩ := exists_order_envelope a hi hn m
  exact ⟨fun t => B * q t, hqi.const_mul B, fun t ht => mul_nonneg hB (hqp t ht).le,
    fun t ht => hF t ht (q t) (hqp t ht) (fun j hj => hqa j hj t ht)⟩

/-- Integrating the fixed covariant derivative of the actual velocity controls
the difference of metric jets at any two times, in the initial metric units. -/
theorem IsMetricVelocity.metric_derivative_tail
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (m : ℕ) (b : ℝ → ℝ) (hi : IntegrableOn b (Ioi 0)) (hn : ∀ t ≥ 0, 0 ≤ b t)
    (hb : ∀ t ≥ 0, ∀ x,
      Real.sqrt (normSq0S (g 0) x (2 + m) (iterCov (g 0) 2 (v t) m x)) ≤ b t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : M) :
    metricDerivNorm m (g s) (g t) (g 0) x ≤ ∫ r in Ioi s, b r := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (g 0) x
  have hinv : MetricInverseInBasis (g 0) x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := metricInverseInBasis_of_orthonormal (g 0) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  let F (r : ℝ) := fixedComponents (g 0) x m basis (metricTensorField (g r))
  let V (r : ℝ) := fixedComponents (g 0) x m basis (v r)
  have hdiff : fixedComponents (g 0) x m basis (metricTensorField (g t) - metricTensorField (g s)) =
      F t - F s := by
    unfold F fixedComponents
    rw [← map_sub]
    congr 1
    funext i
    rw [DifferentialGeometry.CheegerGromovCompactness.iterCov_sub]
    rfl
  have hnorm : ‖F t - F s‖ = metricDerivNorm m (g s) (g t) (g 0) x := by
    rw [← hdiff, fixedComponents_norm _ _ _ basis hinv, metricDerivNorm_symm,
      metricDerivNorm_eq_iterCov _ _ _ _ basis hinv]
  have hd (r : ℝ) (hr : 0 ≤ r) : HasDerivAt F (V r) r :=
    fixedComponents_hasDerivAt hv hg hreg (g 0) x m basis hr
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    (hi.mono_set (fun r hr => hs.trans_lt hr.1))
  have hΔ : ‖F t - F s‖ ≤ ∫ r in s..t, b r := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hst
      (fun r hr => (hd r (hs.trans hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (hs.trans hr.1.le)).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall (fun r hr => ?_)) hI
    rw [(hd r (hs.trans hr.1.le)).deriv]
    exact (fixedComponents_norm _ _ _ basis hinv _).le.trans (hb r (hs.trans hr.1.le) x)
  have hsum := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hs))
    (hi.mono_set (Ioi_subset_Ioi (hs.trans hst)))
  have htail : 0 ≤ ∫ r in Ioi t, b r := setIntegral_nonneg measurableSet_Ioi
    (fun r hr => hn r ((hs.trans hst).trans hr.le))
  rw [← hnorm]
  linarith only [hΔ, hsum, htail]

/-- The zero-order bound follows by comparing the two inner products in a
moving orthonormal basis. Together with the positive-order induction it gives
fixed-gauge precompactness for every time sequence. -/
theorem HasMovingVelocityBounds.exists_all_fixed_metric_bounds
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ L : ℝ, ∀ t ≥ 0, ∀ x, metricCovDerivNorm m (g t) (g 0) x ≤ L := by
  intro m
  by_cases hm : 1 ≤ m
  · obtain ⟨L, _, hL⟩ := h.exists_fixed_metric_bounds hv hg hreg hi hn m
    exact ⟨L, hL hm⟩
  · have hm0 : m = 0 := by omega
    subst m
    obtain ⟨hC, heq⟩ := h.equivalence hv (hi 0) (hn 0)
    exact ⟨_, fun t ht x => covNorm0_le (g t) (g 0) x hC ((heq t ht).2.2 x (mem_univ x))⟩

end RicciFlow.Geometry.Metric

end

end

section

/-! # Smooth convergence on the original manifold from the moving metric velocity

All time hypotheses concern the actual velocity and its derivatives in the
evolving metric. The moving-to-fixed estimate gives integrable speeds in one
connection. A fixed-gauge compactness argument on the integer times supplies a
smooth metric. Each fixed derivative moves by at most the integral of its speed,
so the same metric is approached at every real time. The final comparison
identifies these bounds with ordinary derivatives of metric coefficients in
fixed charts.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Topology _root_.Manifold ContDiff Interval BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A single smooth metric on the original manifold, with a uniform error at
every order and every time. Any integrable speed bound in the fixed connection
gives its own quantitative tail. -/
theorem HasMovingVelocityBounds.exists_smooth_metric_limit_with_tails [Nonempty M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∃ G : SmoothRiemannianMetric I M, ∀ m (b : ℝ → ℝ), IntegrableOn b (Ioi 0) →
      (∀ t ≥ 0, 0 ≤ b t) → (∀ t ≥ 0, ∀ x, Real.sqrt (normSq0S (g 0) x (2 + m)
        (iterCov (g 0) 2 (v t) m x)) ≤ b t) →
      ∀ t ≥ 0, ∀ x, metricDerivNorm m (g t) G (g 0) x ≤ ∫ r in Ioi t, b r := by
  classical
  choose L hL using h.exists_all_fixed_metric_bounds hv hg hreg hi hn
  let seq (k : ℕ) := g (k : ℝ)
  obtain ⟨φ, hφ, G, hG⟩ := metricCInf_refs (I := I) (inferInstance : Nonempty M) (g 0)
    (fun _ => g 0) seq (fun _ q _ _ _ => ⟨L q, fun k x _ => hL q k k.cast_nonneg x⟩)
    ⟨Real.exp (-(∫ r in Ioi 0, a 0 r)), Real.exp_pos _,
      fun k x u => ((h.relative hv).metric_equivalence (hi 0) (hn 0) k.cast_nonneg x u).1⟩
  refine ⟨G, fun m b hbi hbn hbd t ht x => ?_⟩
  by_contra! hbad
  let ε := metricDerivNorm m (g t) G (g 0) x - ∫ r in Ioi t, b r
  have hε : 0 < ε := sub_pos.mpr hbad
  obtain ⟨k, hk⟩ := hG {x} (isCompact_singleton) m ε hε
  obtain ⟨n, hn'⟩ := exists_nat_gt t
  let j := max n k
  have hnj : n ≤ φ j := (le_max_left _ _).trans (hφ.id_le j)
  have htt : t ≤ (φ j : ℝ) := hn'.le.trans (by exact_mod_cast hnj)
  have hfirst := hv.metric_derivative_tail hg hreg m b hbi hbn hbd ht htt x
  have hsecond := (derivNorm_le_sup (I := I) isCompact_singleton le_rfl _ _ (g 0)
    (mem_singleton x)).trans_lt (hk j (le_max_right _ _))
  have htri := metricDerivNorm_triangle m (g t) (seq (φ j)) G (g 0) x
  dsimp only [seq] at htri hsecond
  linarith only [hfirst, hsecond, htri]

/-- Integrable uniform bounds on the moving derivatives of the actual velocity
give a smooth limit in every fixed covariant derivative, uniformly in space. -/
theorem HasMovingVelocityBounds.exists_smooth_metric_limit [Nonempty M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∃ G : SmoothRiemannianMetric I M, ∃ b : ℕ → ℝ → ℝ,
      (∀ m, IntegrableOn (b m) (Ioi 0)) ∧ (∀ m t, 0 ≤ t → 0 ≤ b m t) ∧
      ∀ m t, 0 ≤ t → ∀ x, metricDerivNorm m (g t) G (g 0) x ≤ ∫ r in Ioi t, b m r := by
  obtain ⟨G, hG⟩ := h.exists_smooth_metric_limit_with_tails hv hg hreg hi hn
  choose b hbi hbn hbd using h.exists_fixed_velocity_bounds hv hg hreg hi hn
  exact ⟨G, b, hbi, hbn, fun m => hG m (b m) (hbi m) (hbn m) (hbd m)⟩

/-- If the moving m-th derivative of the true metric velocity decays
exponentially with rate β(m), and these positive rates decrease with order,
the same rates hold for the fixed derivatives of the difference from a
single smooth limiting metric. -/
theorem HasMovingVelocityBounds.exists_smooth_metric_limit_of_exponential [Nonempty M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {A β : ℕ → ℝ}
    (h : HasMovingVelocityBounds g v (fun j t => A j * Real.exp (-β j * t)))
    (hv : IsMetricVelocity g v) (hg : MetricFamilySmoothOn (I := I) D g)
    (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t) (hA : ∀ j, 0 ≤ A j)
    (hβ : ∀ j, 0 < β j) (hmono : Antitone β) :
    ∃ G : SmoothRiemannianMetric I M, ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      metricDerivNorm m (g t) G (g 0) x ≤ B * Real.exp (-β m * t) := by
  classical
  let a (j : ℕ) (r : ℝ) := A j * Real.exp (-β j * r)
  have hi (j : ℕ) : IntegrableOn (a j) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (hβ j)) 0).const_mul _
  have hn (j : ℕ) (r : ℝ) (_ : 0 ≤ r) : 0 ≤ a j r := mul_nonneg (hA j) (Real.exp_pos _).le
  obtain ⟨G, hG⟩ := h.exists_smooth_metric_limit_with_tails hv hg hreg hi hn
  refine ⟨G, fun m => ?_⟩
  obtain ⟨C, hC, he⟩ := h.exists_fixed_velocity_factor hv hg hreg hi hn m
  let S := 1 + ∑ j ∈ Finset.range (m + 1), A j
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hA j)
  let b (r : ℝ) := (C * S) * Real.exp (-β m * r)
  have hbi : IntegrableOn b (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (hβ m)) 0).const_mul _
  have hbn (r : ℝ) (_ : 0 ≤ r) : 0 ≤ b r :=
    mul_nonneg (mul_nonneg hC hS.le) (Real.exp_pos _).le
  have hbd (r : ℝ) (hr : 0 ≤ r) (y : M) :
      Real.sqrt (normSq0S (g 0) y (2 + m) (iterCov (g 0) 2 (v r) m y)) ≤ b r := by
    have hj (j : ℕ) (hjm : j ≤ m) : A j ≤ S := by
      have hs := Finset.single_le_sum (s := Finset.range (m + 1)) (f := A) (fun k _ => hA k)
        (Finset.mem_range.mpr (by omega : j < m + 1))
      dsimp only [S]
      linarith
    have hcommon (j : ℕ) (hjm : j ≤ m) : a j r ≤ S * Real.exp (-β m * r) := by
      exact mul_le_mul (hj j hjm) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hmono hjm)) hr)) (Real.exp_pos _).le hS.le
    have hfixed := he r hr _ (mul_pos hS (Real.exp_pos _)) hcommon y
    simpa only [b, mul_assoc] using hfixed
  refine ⟨C * S / β m, div_nonneg (mul_nonneg hC hS.le) (hβ m).le, fun t ht x => ?_⟩
  have htail := hG m b hbi hbn hbd t ht x
  dsimp only [b] at htail
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (hβ m))] at htail
  convert htail using 1
  ring

/-- Any all-orders fixed-covariant tail estimate gives quantitative convergence
for ordinary partial derivatives of the actual metric coefficients, uniformly
on a compact part of a fixed coordinate chart. One constant works for every
time, point, and pair of frame indices on that chart. -/
theorem chart_derivative_tail_of_metric_derivative_tail
    (g : ℝ → SmoothRiemannianMetric I M) (G ref : SmoothRiemannianMetric I M)
    (b : ℕ → ℝ → ℝ) (h : ∀ m t, 0 ≤ t → ∀ x,
      metricDerivNorm m (g t) G ref x ≤ ∫ r in Ioi t, b m r)
    (p : M) {K : Set E} (hK : IsCompact K) (hKs : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ z ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
      ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) (g t) p i j) z -
        iteratedFDeriv ℝ m (chartGramOnE (I := I) G p i j) z‖ ≤
        C * ∑ k ∈ Finset.range (m + 1), ∫ r in Ioi t, b k r := by
  let U := (extChartAt I p).symm '' K
  have hU : IsCompact U := hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKs)
  have hUs : U ⊆ (chartAt H p).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target (hKs hy)
  obtain ⟨C, hC, he⟩ := chartJet_sub_le ref p hU hUs m
  refine ⟨C, hC, fun t ht z hz i j => ?_⟩
  have hjet := he (g t) G ((extChartAt I p).symm z) ⟨z, hz, rfl⟩ i j
  rw [(extChartAt I p).right_inv (hKs hz)] at hjet
  exact hjet.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k t ht _) hC)

end RicciFlow.Geometry.Metric

end

end

section

/-! # Sectional curvature under convergence through two spatial derivatives -/

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness
open Set Filter DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- With the base point and spanning vectors fixed, convergence of the metric
through order two gives convergence of the sectional curvature of their plane.
The Gram determinant in the denominator is strictly positive at the limit. -/
theorem MetricCPConvergenceOn.tendsto_sectionalCurvature [I.Boundaryless]
    {G : ℕ → SmoothRiemannianMetric I M} {g ref : SmoothRiemannianMetric I M}
    {K : Set M} (h : MetricCPConvergenceOn K 2 G g ref) (hK : IsCompact K)
    {x : M} (hx : x ∈ K) (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    Tendsto (fun k => sectionalCurvature (G k) x v w) atTop
      (𝓝 (sectionalCurvature g x v w)) := by
  have hrm := h.tendsto_metricRm04StandardAt hK hx v w w v
  have hden := ((h.tendsto_inner hK hx v v).mul (h.tendsto_inner hK hx w w)).sub
    ((h.tendsto_inner hK hx v w).pow 2)
  have hp := sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
  rw [sectionalCurvature_eq_metricRm04StandardAt_div g x v w]
  apply (hrm.div hden hp.ne').congr
  intro k
  exact (sectionalCurvature_eq_metricRm04StandardAt_div (G k) x v w).symm
-- End of MetricCPConvergenceOn.tendsto_sectionalCurvature

/-- Uniform bounds at each derivative order with a positive rate give the
usual fixed-gauge smooth convergence on every compact set along integer times. -/
theorem metricCInfConvergenceOn_of_exponential
    (G : ℝ → SmoothRiemannianMetric I M) (g ref : SmoothRiemannianMetric I M)
    {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    (h : ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ 0, ∀ x : M,
      metricDerivNorm j (G t) g ref x ≤ A * Real.exp (-γ j * t)) (K : Set M) :
    MetricCInfConvergenceOn K (fun k : ℕ => G k) g ref := by
  intro p ε hε
  have he (j : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ x : M,
      metricDerivNorm j (G k) g ref x ≤ ε / 2 := by
    obtain ⟨A, _, hA⟩ := h j
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (hγ j))
    have hz : Tendsto (fun k : ℕ => A * Real.exp (-γ j * k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, mul_zero] using
        (tendsto_const_nhds (x := A)).mul ht
    filter_upwards [hz.eventually (Iio_mem_nhds (half_pos hε))] with k hk x
    exact (hA k k.cast_nonneg x).trans (le_of_lt hk)
  have hall := (Finset.eventually_all (I := Finset.range (p + 1)) (l := atTop)
    (p := fun j (k : ℕ) => ∀ x : M, metricDerivNorm j (G k) g ref x ≤ ε / 2)).2
    (fun j _ => he j)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hall
  refine ⟨k₀, fun k hk => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact metricDerivNormSupOn_le_of_forall K p (G k) g ref _ (half_pos hε).le
    (fun j hj x _ => hk₀ k hk j (Finset.mem_range.mpr (by omega)) x)
-- End of metricCInfConvergenceOn_of_exponential

end DifferentialGeometry.CheegerGromovCompactness

end

end

section

/-! # Smooth convergence of the remaining-time metric on the original manifold -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open SolutionOn
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hpos hD in
/-- On the original tangent bundle, the remaining-time metrics converge to a
single smooth metric. Each fixed covariant derivative has an exponential tail
in logarithmic time, uniformly at every point of the closed manifold. -/
theorem hamilton_remainingTime_smooth_metric :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ β : ℝ, 0 < β ∧ ∃ L : SmoothRiemannianMetric I M,
      ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ σ ≥ 0, ∀ x : M,
        let G := P.S.remainingTimeMetric T b hb
        metricDerivNorm j (G σ) L (G 0) x ≤ A * Real.exp (-(β / 2 ^ j) * σ) := by
  classical
  let : I.Boundaryless := hM.2.2.1
  let : Nonempty M := hM.2.1.toNonempty
  obtain ⟨b, hb, β, C, hβ, _, hreg, hspeed⟩ := hamilton_logarithmic_speed_bound P hT hM hpos hD
  have hnear := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) (1 / 2) (by norm_num)
  have hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ 2 := by
    filter_upwards [hnear] with t ht x
    have he : |(T - t) * P.S.scalar t x - 3 / 2| < 1 / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using ht x
    linarith only [(abs_lt.mp he).2]
  let G := P.S.remainingTimeMetric T b hb
  let v := fun σ => remainingTimeMetricSpeed (G σ)
  let rate (j : ℕ) := β / 2 ^ j
  choose A hA hbound using remainingTimeMetric_speed_derivatives_on_halfLine hT hM hpos P hD
    hb hβ hreg hscalar hspeed
  have hm : _root_.RicciFlow.Geometry.Metric.HasMovingVelocityBounds G v
      (fun j σ => A j * Real.exp (-rate j * σ)) := hbound
  have hv : _root_.RicciFlow.Geometry.Metric.IsMetricVelocity G v := fun σ hσ =>
    P.S.remainingTimeMetricSpeed_hasDerivAt P.isSmooth.isSolution hb (hreg σ hσ)
  have hrate (j : ℕ) : 0 < rate j := by dsimp [rate]; positivity
  have hanti : Antitone rate := by
    intro a b hab
    exact div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
  obtain ⟨L, hL⟩ := hm.exists_smooth_metric_limit_of_exponential hv
    (P.S.remainingTimeMetric_family_smooth P.isSmooth.isSolution hb (hreg 0 le_rfl))
    (logarithmicRegularInterval_regular_mem_nhds P.D T b hreg) hA hrate hanti
  exact ⟨b, hb, β, hβ, L, hL⟩
-- End of hamilton_remainingTime_smooth_metric

include hM hpos hD in
/-- The smooth metric obtained on the original manifold has sectional curvature
one quarter on every two-plane. Its fixed-gauge convergence holds for the
whole logarithmic family, with one exponential rate for each derivative order. -/
theorem hamilton_remainingTime_round_smooth_metric :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ β : ℝ, 0 < β ∧ ∃ L : SmoothRiemannianMetric I M,
      (∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ σ ≥ 0, ∀ x : M,
        let G := P.S.remainingTimeMetric T b hb
        metricDerivNorm j (G σ) L (G 0) x ≤ A * Real.exp (-(β / 2 ^ j) * σ)) ∧
      ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4 := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨b, hb, β, hβ, L, hL⟩ := hamilton_remainingTime_smooth_metric P hT hM hpos hD
  let G := P.S.remainingTimeMetric T b hb
  let γ (j : ℕ) := β / 2 ^ j
  have hγ (j : ℕ) : 0 < γ j := by dsimp [γ]; positivity
  have hconv := metricCInfConvergenceOn_of_exponential G L (G 0) hγ hL univ
  have hd : Tendsto (remainingDuration b) atTop (𝓝 0) := by
    change Tendsto (fun σ : ℝ => b * Real.exp (-σ)) atTop (𝓝 0)
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := b)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have ht : Tendsto (logObservationTime T b) atTop (𝓝[<] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun σ => sub_lt_self T (remainingDuration_pos hb σ))⟩
    simpa only [sub_zero, logObservationTime] using! (tendsto_const_nhds (x := T)).sub hd
  refine ⟨b, hb, β, hβ, L, hL, fun x v w hvw => ?_⟩
  have hgeom := (hconv 2).tendsto_sectionalCurvature hM.1.isCompact_univ (mem_univ x) v w hvw
  have hplane : Tendsto (fun σ : ℝ => sectionalCurvature (G σ) x v w) atTop (𝓝 (1 / 4)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (eventually_remainingTime_sectional_close_to_quarter
      P hT hM hpos hD hε)] with σ hσ
    have he := hσ x v w hvw
    have heq : T - logObservationTime T b σ = remainingDuration b σ := by
      dsimp [logObservationTime]
      ring
    rw [heq] at he
    simpa only [Real.dist_eq, G, remainingTimeMetric, sectionalCurvature_scaleMetric,
      inv_inv] using he
  exact tendsto_nhds_unique hgeom (hplane.comp tendsto_natCast_atTop_atTop)
-- End of hamilton_remainingTime_round_smooth_metric

include hM hpos hD in
/-- In the original time variable the smooth rescaled metrics converge to the
same constant-curvature metric. Each fixed derivative has a uniform positive
power rate on M, measured in one fixed late reference metric. -/
theorem hamilton_remainingTime_round_metric_original_clock :
    ∃ L ref : SmoothRiemannianMetric I M, ∃ β : ℝ, 0 < β ∧
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝[<] T, ∀ hu : 0 < T - t, ∀ x : M,
        let G := scaleMetric (T - t)⁻¹ (inv_pos.mpr hu) (P.S.base.metric t)
        metricDerivNorm j G L ref x ≤ A * (T - t) ^ (β / 2 ^ j) := by
  obtain ⟨b, hb, β, hβ, L, hL, hplane⟩ := hamilton_remainingTime_round_smooth_metric
    P hT hM hpos hD
  refine ⟨L, P.S.remainingTimeMetric T b hb 0, β, hβ, hplane, fun j => ?_⟩
  obtain ⟨B, hB, hj⟩ := hL j
  let γ := β / 2 ^ j
  refine ⟨B / b ^ γ, by positivity, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self T hb))]
    with t ht hu x
  change T - b < t at ht
  let u := T - t
  let σ := -Real.log (u / b)
  have hratio : 0 < u / b := div_pos hu hb
  have hσ : 0 ≤ σ := neg_nonneg.mpr (Real.log_nonpos hratio.le
    ((div_le_one hb).mpr (by dsimp [u]; linarith only [ht])))
  have hd : remainingDuration b σ = u := by
    dsimp [remainingDuration, σ]
    rw [neg_neg, Real.exp_log hratio]
    field_simp
  have htime : logObservationTime T b σ = t := by
    rw [logObservationTime, hd]
    dsimp [u]
    ring
  have hmetric : P.S.remainingTimeMetric T b hb σ =
      scaleMetric u⁻¹ (inv_pos.mpr hu) (P.S.base.metric t) := by
    unfold remainingTimeMetric
    simp only [htime, hd]
  have hh := hj σ hσ x
  dsimp only at hh ⊢
  rw [hmetric] at hh
  have hpower : Real.exp (-γ * σ) = u ^ γ / b ^ γ := by
    rw [← Real.div_rpow hu.le hb.le, Real.rpow_def_of_pos hratio]
    congr 1
    dsimp [σ]
    ring
  change _ ≤ B * Real.exp (-γ * σ) at hh
  rw [hpower] at hh
  exact hh.trans_eq (by ring)
-- End of hamilton_remainingTime_round_metric_original_clock

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Matching a smooth metric to a prescribed volume -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Total Riemannian volume, as a real number. -/
def volume (g : SmoothRiemannianMetric I M) : ℝ :=
  (riemannianVolumeMeasure I M g).real univ

/-- The spatially averaged scalar curvature of the metric. -/
def averageScalar (g : SmoothRiemannianMetric I M) : ℝ :=
  (∫ x, metricScalarAt g x ∂riemannianVolumeMeasure I M g) / volume g

/-- The constant multiplying the metric to prescribe its total volume. -/
def factor (V₀ : ℝ) (g : SmoothRiemannianMetric I M) : ℝ :=
  (V₀ / volume g) ^ (2 / (Module.finrank ℝ E : ℝ))

theorem volume_pos [Nonempty M] (g : SmoothRiemannianMetric I M) : 0 < volume g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact measureReal_univ_pos

theorem factor_pos [Nonempty M] {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    0 < factor V₀ g :=
  Real.rpow_pos_of_pos (div_pos hV (volume_pos g)) _

/-- The homothetic metric with the prescribed total volume in positive dimension. -/
def metric [Nonempty M] (V₀ : ℝ) (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric I M :=
  scaleMetric (factor V₀ g) (factor_pos hV g) g

theorem volume_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    volume (scaleMetric c hc g) = (Real.sqrt c) ^ Module.finrank ℝ E * volume g := by
  simp only [volume, Measure.real, volume_scale_apply c hc g, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Prescribing the volume by a single constant gives that exact volume. -/
theorem volume_metric [Nonempty M] (hdim : 0 < Module.finrank ℝ E)
    {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) : volume (metric V₀ hV g) = V₀ := by
  let n : ℝ := Module.finrank ℝ E
  have hn : n ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have hq : 0 < V₀ / volume g := div_pos hV (volume_pos g)
  rw [metric, volume_scale, factor, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
  rw [show 2 / n * (1 / 2) * n = 1 by field_simp, Real.rpow_one]
  exact div_mul_cancel₀ _ (volume_pos g).ne'
-- End of volume_metric

/-- The volume factors in an average cancel, leaving the inverse metric scale. -/
theorem averageScalar_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    averageScalar (scaleMetric c hc g) = c⁻¹ * averageScalar g := by
  let d := Module.finrank ℝ E
  have hf : (Real.sqrt c) ^ d ≠ 0 := (pow_pos (Real.sqrt_pos.mpr hc) _).ne'
  simp only [averageScalar, metricScalarAt_scaleMetric, volume_scale, volume_scaleMetric,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, integral_const_mul]
  field_simp [hf, d]
-- End of averageScalar_scale

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volumes in a compact metric limit and the round three-sphere -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.RoundLimitVolume

open MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform upper bound between two metric quadratic forms bounds the
Riemannian volume of the same set in the two metrics. -/
theorem volume_le_of_metric_bound (g h : SmoothRiemannianMetric I M) {q : ℝ} (hq : 0 < q)
    (hbound : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ q * g.inner x v v)
    (B : Set M) :
    (riemannianVolumeMeasure I M h).real B ≤
      Real.sqrt (q ^ Module.finrank ℝ E) * (riemannianVolumeMeasure I M g).real B := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have h := volumeMeasure_le g h hq hbound B
  rw [Measure.smul_apply, smul_eq_mul] at h
  have htop : ENNReal.ofReal (Real.sqrt (q ^ Module.finrank ℝ E)) * μ B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)
  have hr := ENNReal.toReal_mono htop h
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hr
-- End of volume_le_of_metric_bound

/-- Uniform upper and lower metric comparisons approaching equality imply
convergence of actual Riemannian volumes on any fixed set of a compact manifold. -/
theorem volume_tendsto_of_metric_bounds {P : Type*} {l : Filter P}
    (g : SmoothRiemannianMetric I M) (h : P → SmoothRiemannianMetric I M)
    (q : P → ℝ) (hq : Tendsto q l (𝓝 1)) (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : M) (v : TangentSpace I x),
      (h i).inner x v v ≤ q i * g.inner x v v ∧
      g.inner x v v ≤ q i * (h i).inner x v v) (B : Set M) :
    Tendsto (fun i => (riemannianVolumeMeasure I M (h i)).real B) l
      (𝓝 ((riemannianVolumeMeasure I M g).real B)) := by
  let V := (riemannianVolumeMeasure I M g).real B
  let c := fun i => Real.sqrt (q i ^ Module.finrank ℝ E)
  have hc : Tendsto c l (𝓝 1) := by
    simpa only [one_pow, Real.sqrt_one, c] using (hq.pow (Module.finrank ℝ E)).sqrt
  have hupper : Tendsto (fun i => c i * V) l (𝓝 V) := by
    simpa only [one_mul] using hc.mul_const V
  have hlower : Tendsto (fun i => V / c i) l (𝓝 V) := by
    have h : Tendsto (fun i => V / c i) l (𝓝 (V / 1)) :=
      Tendsto.div tendsto_const_nhds hc one_ne_zero
    simpa only [div_one] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [hqpos, hbounds] with i hi hb
    apply (div_le_iff₀ (Real.sqrt_pos.2 (pow_pos hi _))).2
    rw [mul_comm]
    exact volume_le_of_metric_bound (h i) g hi (fun x v => (hb x v).2) B
  · filter_upwards [hqpos, hbounds] with i hi hb
    exact volume_le_of_metric_bound g (h i) hi (fun x v => (hb x v).1) B
-- End of volume_tendsto_of_metric_bounds

/-- In dimension three, scaling the metric by a positive number multiplies real
Riemannian volume by the cube of its square root. -/
theorem real_volume_scale_three (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (B : Set M) :
    (riemannianVolumeMeasure I M (scaleMetric c hc g)).real B =
      (Real.sqrt c) ^ 3 * (riemannianVolumeMeasure I M g).real B := by
  simp only [Measure.real, volume_scale_apply c hc g, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
-- End of real_volume_scale_three

section ComparisonMaps

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [I.Boundaryless]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Once the comparison maps are diffeomorphisms, uniform convergence as
quadratic forms identifies the rescaled total volumes on the original
three-manifold with the total Riemannian volume of the limit. -/
theorem rescaled_total_volume_of_comparison_maps {P : Type*} {l : Filter P}
    (hdim : Module.finrank ℝ E = 3) (g : P → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (Q : P → ℝ) (hQ : ∀ i, 0 < Q i)
    (Φ : P → N ≃ₘ⟮I, I⟯ M) (q : P → ℝ) (hq : Tendsto q l (𝓝 1))
    (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : N) (v : TangentSpace I x),
      let k := Diffeomorph.pullbackMetric (scaleMetric (Q i) (hQ i) (g i)) (Φ i)
      k.inner x v v ≤ q i * h.inner x v v ∧ h.inner x v v ≤ q i * k.inner x v v) :
    Tendsto (fun i => Real.sqrt (Q i) ^ 3 * (riemannianVolumeMeasure I M (g i)).real univ) l
      (𝓝 ((riemannianVolumeMeasure I N h).real univ)) := by
  let k := fun i => Diffeomorph.pullbackMetric (scaleMetric (Q i) (hQ i) (g i)) (Φ i)
  have hlimit := volume_tendsto_of_metric_bounds h k q hq hqpos hbounds univ
  apply hlimit.congr fun i => ?_
  change (riemannianVolumeMeasure I N (Diffeomorph.pullbackMetric _ (Φ i))).real univ = _
  rw [← real_volume_scale_three hdim (g i) (hQ i) univ]
  simp only [Measure.real, riemannianVolumeMeasure_pullback,
    Measure.map_apply (Φ i).symm.continuous.measurable MeasurableSet.univ, preimage_univ]
-- End of rescaled_total_volume_of_comparison_maps

end ComparisonMaps

/-- The radial integral arising from the area of concentric two-spheres on
the round three-sphere in colatitude coordinates. -/
theorem round_three_radial_integral (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, (4 * Real.pi * a ^ 3) * Real.sin θ ^ 2) =
      2 * Real.pi ^ 2 * a ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi]
  ring
-- End of round_three_radial_integral

end RicciFlow.RoundLimitVolume

end

end

section

/-! # Changing a smooth limiting family to a prescribed volume

Scaling a metric multiplies volume by a power of the scale. A relative
quadratic-form error therefore controls its volume scale with the same order
of error. The scale is constant in space, so higher spatial derivatives obey
the same fixed-gauge decay estimates after normalization.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open scoped _root_.Topology _root_.Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

/-- A constant preliminary change of scale is cancelled exactly by matching
to a prescribed volume in any positive dimension. -/
theorem factor_scaleMetric (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    factor V (scaleMetric c hc g) = c⁻¹ * factor V g := by
  let n := Module.finrank ℝ E
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have hpow : ((Real.sqrt c) ^ n) ^ (2 / (n : ℝ)) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
      show (n : ℝ) * (2 / n) = 2 by field_simp, Real.rpow_two, Real.sq_sqrt hc.le]
  have heq : V / ((Real.sqrt c) ^ n * volume g) = (V / volume g) / (Real.sqrt c) ^ n := by
    ring
  rw [factor, volume_scale, heq, Real.div_rpow (div_pos hV (volume_pos g)).le
    (pow_nonneg (Real.sqrt_nonneg _) n), hpow]
  dsimp only [factor, n]
  ring

/-- Matching a prescribed volume removes an arbitrary positive homothety. -/
theorem metric_scaleMetric (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    metric V hV (scaleMetric c hc g) = metric V hV g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [metric, scaleMetric_inner, factor_scaleMetric hdim hV g hc]
  field_simp

/-- A larger quadratic form has greater volume and needs a smaller
multiplicative factor to reach a given volume. -/
theorem factor_antitone_of_metric_le (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    {g h : SmoothRiemannianMetric I M}
    (hle : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ h.inner x v v) :
    factor V h ≤ factor V g := by
  have hvol : volume g ≤ volume h := by
    have hv := _root_.RicciFlow.RoundLimitVolume.volume_le_of_metric_bound h g zero_lt_one
      (fun x v => by simpa only [one_mul] using hle x v) univ
    change volume g ≤ Real.sqrt (1 ^ Module.finrank ℝ E) * volume h at hv
    simpa only [one_pow, Real.sqrt_one, one_mul] using hv
  apply Real.rpow_le_rpow (div_pos hV (volume_pos h)).le _ (by positivity)
  exact div_le_div_of_nonneg_left hV.le (volume_pos g) hvol

/-- The relative error in the volume factor is at most twice the relative
quadratic-form error once the latter is at most one half. -/
theorem abs_factor_sub_le (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    {g h : SmoothRiemannianMetric I M} {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2)
    (he : ∀ (x : M) (v : TangentSpace I x),
      |g.inner x v v - h.inner x v v| ≤ δ * h.inner x v v) :
    |factor V g - factor V h| ≤ 2 * factor V h * δ := by
  have hp : 0 < 1 - δ := by linarith
  have hq : 0 < 1 + δ := by linarith
  have hLo : ∀ x v, (scaleMetric (1 - δ) hp h).inner x v v ≤ g.inner x v v := by
    intro x v
    rw [scaleMetric_inner]
    linarith only [(abs_le.mp (he x v)).1]
  have hHi : ∀ x v, g.inner x v v ≤ (scaleMetric (1 + δ) hq h).inner x v v := by
    intro x v
    rw [scaleMetric_inner]
    linarith only [(abs_le.mp (he x v)).2]
  have hg := factor_antitone_of_metric_le hdim hV hLo
  have hf := factor_antitone_of_metric_le hdim hV hHi
  rw [factor_scaleMetric hdim hV h hp, ← div_eq_inv_mul] at hg
  rw [factor_scaleMetric hdim hV h hq, ← div_eq_inv_mul] at hf
  have hh := (factor_pos hV h).le
  rw [abs_le]
  constructor
  · have hfg := (div_le_iff₀ hq).mp hf
    by_cases hgh : factor V h ≤ factor V g
    · nlinarith only [hgh, mul_nonneg hh hδ]
    · nlinarith only [hfg, mul_le_mul_of_nonneg_right (le_of_not_ge hgh) hδ,
        mul_nonneg hh hδ]
  · have hg' := (le_div_iff₀ hp).mp hg
    by_cases hgh : factor V h ≤ factor V g
    · nlinarith only [hg', mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hgh)]
    · nlinarith only [le_of_not_ge hgh, mul_nonneg hh hδ]


-- End of abs_factor_sub_le

/-- The volume factor is continuous on the whole carrier, including the
initial time. Continuity of the metric coefficients suffices at an endpoint. -/
theorem continuousOn_factor_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {V : ℝ} (hV : 0 < V) :
    ContinuousOn (fun t => factor V (g t)) D.carrier := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hc : ContinuousOn (fun s => volume (g s)) D.carrier := by
    have h := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
      g hg.chartGramMatrix_continuousOn_carrier (fun _ _ => (1 : ℝ)) continuousOn_const
      isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
    simpa only [volume, integral_const, smul_eq_mul, mul_one] using h
  intro t ht
  exact (continuousWithinAt_const.div (hc t ht) (volume_pos _).ne').rpow_const
    (Or.inl (div_pos hV (volume_pos _)).ne')

/-- Matching a metric to its own volume fixes the metric. -/
theorem metric_own_volume (g : SmoothRiemannianMetric I M) :
    metric (volume g) (volume_pos g) g = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [metric, scaleMetric_inner, factor, div_self (volume_pos g).ne', Real.one_rpow, one_mul]

variable [CompleteSpace E]

/-- A uniform order-zero error in any fixed metric gives the same rate of
error for the volume factor. The parameter may approach infinity, a finite
singular time, or any other filter. -/
theorem exists_factor_error_of_metric_error {P : Type*} {l : Filter P}
    (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : P → SmoothRiemannianMetric I M) (L ref : SmoothRiemannianMetric I M)
    {e : P → ℝ} (he : Tendsto e l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ e s)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ᶠ s in l, ∀ x, metricDerivNorm 0 (g s) L ref x ≤ A * e s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in l, |factor V (g s) - factor V L| ≤ B * e s := by
  obtain ⟨C, hC⟩ := equivOn_compact isCompact_univ L ref
  let n : ℝ := Module.finrank ℝ E
  let d := n * A * C
  have hC0 : 0 ≤ C := zero_le_one.trans hC.1
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hn0 hA) hC0
  have hde : Tendsto (fun s => d * e s) l (𝓝 0) := by simpa only [mul_zero] using he.const_mul d
  refine ⟨2 * factor V L * d, mul_nonneg (mul_nonneg (by norm_num) (factor_pos hV L).le) hd, ?_⟩
  filter_upwards [h, hn, hde.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with s hs hns hds
  have hrel (x : M) (u : TangentSpace I x) :
      |(g s).inner x u u - L.inner x u u| ≤ (d * e s) * L.inner x u u := by
    have hcomp := (hC.2 x (mem_univ x) u).2
    have href : 0 ≤ ref.inner x u u := metric_inner_self_nonneg ref x u
    have hdiff := metricQuadFormDiff_le_metricDerivNorm (g s) L ref x u
    change |(g s).inner x u u - L.inner x u u| ≤ n * metricDerivNorm 0 (g s) L ref x *
      ref.inner x u u at hdiff
    calc _ ≤ n * metricDerivNorm 0 (g s) L ref x * ref.inner x u u := hdiff
         _ ≤ (n * (A * e s)) * (C * L.inner x u u) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hs x) hn0) hcomp href
                (mul_nonneg hn0 (mul_nonneg hA hns))
         _ = _ := by dsimp only [d]; ring
  exact (abs_factor_sub_le hdim hV (mul_nonneg hd hns) hds.le hrel).trans_eq (by ring)

/-- The normalized metric converges with the same rate at order m whenever
the order-zero error decays at least as fast. All derivatives and norms are in
one fixed reference connection and metric. -/
theorem exists_normalized_error_of_metric_errors {P : Type*} {l : Filter P}
    (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : P → SmoothRiemannianMetric I M) (L ref : SmoothRiemannianMetric I M)
    {e f : P → ℝ} (he : Tendsto e l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ e s)
    (hef : ∀ᶠ s in l, e s ≤ f s) {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ᶠ s in l, ∀ x, metricDerivNorm 0 (g s) L ref x ≤ A * e s)
    (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ᶠ s in l, ∀ x, metricDerivNorm m (g s) L ref x ≤ B * f s) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ s in l, ∀ x,
      metricDerivNorm m (metric V hV (g s)) (metric V hV L) ref x ≤ Q * f s := by
  obtain ⟨C, hC, hcf⟩ := exists_factor_error_of_metric_error hdim hV g L ref he hn hA h0
  obtain ⟨J, hJ⟩ := metricCovDerivNorm_bddOn isCompact_univ m L ref
  have hz : Tendsto (fun s => C * e s) l (𝓝 0) := by simpa only [mul_zero] using he.const_mul C
  have hc := factor_pos hV L
  let Q := (factor V L + 1) * B + C * max J 0
  refine ⟨Q, add_nonneg (mul_nonneg (by linarith only [hc]) hB)
    (mul_nonneg hC (le_max_right _ _)), ?_⟩
  filter_upwards [hn, hef, hm, hcf, hz.eventually (gt_mem_nhds zero_lt_one)]
    with s hns hfe hms hcs hs
  intro x
  have hscale : factor V (g s) ≤ factor V L + 1 := by linarith only [(abs_le.mp hcs).2, hs]
  have htriangle := metricDerivNorm_triangle m (metric V hV (g s))
    (scaleMetric (factor V (g s)) (factor_pos hV _) L) (metric V hV L) ref x
  rw [metric, metricDerivNorm_scaleMetric_both_left, metric,
    metricDerivNorm_scaleMetric_same_metric] at htriangle
  have hJ' := (hJ x (mem_univ x)).trans (le_max_left J 0)
  have hd : 0 ≤ metricDerivNorm m (g s) L ref x := Real.sqrt_nonneg _
  have hl : 0 ≤ metricCovDerivNorm m L ref x := Real.sqrt_nonneg _
  calc _ ≤ factor V (g s) * metricDerivNorm m (g s) L ref x +
              |factor V (g s) - factor V L| * metricCovDerivNorm m L ref x := htriangle
       _ ≤ (factor V L + 1) * (B * f s) + (C * f s) * max J 0 :=
            add_le_add (mul_le_mul hscale (hms x) hd (by linarith only [hc]))
              (mul_le_mul (hcs.trans (mul_le_mul_of_nonneg_left hfe hC)) hJ' hl
                (mul_nonneg hC (hns.trans hfe)))
       _ = _ := by dsimp only [Q]; ring

-- End of exists_normalized_error_of_metric_errors

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volume of a finite Riemannian covering

A smooth isometric sheet preserves the volume of each Borel subset of its base.
Adding the disjoint sheets and gluing the local identities computes the
pushforward measure, including on nonorientable manifolds.
-/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.FiniteCoverVolume

open Set Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : Opens M) : MeasurableSpace U := borel U
private local instance (U : Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : Opens N) : MeasurableSpace V := borel V
private local instance (V : Opens N) : BorelSpace V := ⟨rfl⟩

/-- A sheet on which the projection restricts to an isometric diffeomorphism
has the same Riemannian measure as its base on corresponding Borel subsets. -/
theorem sheet_preimage_volume (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (π : N → M) (hπ : Continuous π)
    (U : Opens M) (V : Opens N) (e : V ≃ₘ⟮I, I⟯ U)
    (hmap : ∀ z : V, (e z : M) = π z)
    (hmetric : h.restrictOpen V = Diffeomorph.pullbackMetric (g.restrictOpen U) e)
    (B : Set M) (hB : MeasurableSet B) (hBU : B ⊆ U) :
    riemannianVolumeMeasure I N h (π ⁻¹' B ∩ (V : Set N)) =
      riemannianVolumeMeasure I M g B := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  let A := π ⁻¹' B ∩ (V : Set N)
  have hA : MeasurableSet A := (hπ.measurable hB).inter V.isOpen.measurableSet
  have hsheet := riemannianVolumeMeasure_restrictOpen_preimage_of_subset h V hA inter_subset_right
  rw [← hsheet, hmetric, riemannianVolumeMeasure_pullback]
  rw [Measure.map_apply e.symm.continuous.measurable (continuous_subtype_val.measurable hA)]
  have hpre : ⇑e.symm ⁻¹' (Subtype.val ⁻¹' A) = (Subtype.val : U → M) ⁻¹' B := by
    ext z
    change (π (e.symm z) ∈ B ∧ ↑(e.symm z) ∈ (V : Set N)) ↔ (z : M) ∈ B
    rw [← hmap, e.apply_symm_apply]
    simp only [Subtype.coe_prop, and_true]
  rw [hpre]
  exact riemannianVolumeMeasure_restrictOpen_preimage_of_subset g U hB hBU
-- End of sheet_preimage_volume

/-- For a Riemannian covering with exactly d isometric sheets over each member
of a countable open cover, the pushforward volume is d times base volume. -/
theorem pushforward_volume_of_finite_cover {J : Type*} [Countable J] (d : ℕ)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (π : N → M) (hπ : Continuous π) (U : J → Opens M)
    (hcover : (⋃ j, (U j : Set M)) = univ) (V : J → Fin d → Opens N)
    (htiles : ∀ j, π ⁻¹' (U j : Set M) = ⋃ k, (V j k : Set N))
    (hdisj : ∀ j, Pairwise fun k l => Disjoint (V j k : Set N) (V j l : Set N))
    (e : ∀ j k, (V j k) ≃ₘ⟮I, I⟯ (U j))
    (hmap : ∀ j k (z : V j k), (e j k z : M) = π z)
    (hmetric : ∀ j k, h.restrictOpen (V j k) =
      Diffeomorph.pullbackMetric (g.restrictOpen (U j)) (e j k)) :
    Measure.map π (riemannianVolumeMeasure I N h) =
      (d : ℝ≥0∞) • riemannianVolumeMeasure I M g := by
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro j
  ext1 B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    Measure.map_apply hπ.measurable (hB.inter (U j).isOpen.measurableSet),
    Measure.smul_apply, smul_eq_mul]
  let C := B ∩ (U j : Set M)
  let tiles := fun k : Fin d => π ⁻¹' C ∩ (V j k : Set N)
  have hC : MeasurableSet C := hB.inter (U j).isOpen.measurableSet
  have hsplit : π ⁻¹' C = ⋃ k, tiles k := by
    ext z
    constructor
    · intro hz
      have hu : z ∈ π ⁻¹' (U j : Set M) := hz.2
      rw [htiles] at hu
      obtain ⟨k, hk⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨k, hz, hk⟩
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact hk.1
  have hd : Pairwise (Disjoint on tiles) := fun k l hkl =>
    (hdisj j hkl).mono inter_subset_right inter_subset_right
  have hm (k : Fin d) : MeasurableSet (tiles k) :=
    (hπ.measurable hC).inter (V j k).isOpen.measurableSet
  have heach (k : Fin d) : riemannianVolumeMeasure I N h (tiles k) =
      riemannianVolumeMeasure I M g C :=
    sheet_preimage_volume g h π hπ (U j) (V j k) (e j k) (hmap j k) (hmetric j k)
      C hC inter_subset_right
  change riemannianVolumeMeasure I N h (π ⁻¹' C) = (d : ℝ≥0∞) * riemannianVolumeMeasure I M g C
  rw [hsplit, measure_iUnion hd hm]
  simp [heach, tsum_fintype, nsmul_eq_mul]
-- End of pushforward_volume_of_finite_cover

end RicciFlow.FiniteCoverVolume

end

end

section

/-
The first notice applies to the book's original additions. The adapted
portions retain their upstream copyright and Apache-2.0 license.
Adapted portions: Copyright 2026 The DifferentialGeometry contributors.
The upstream source is distributed under the Apache License, Version 2.0,
reproduced below. The spherical graph, area formula and hemisphere arguments
are adapted from
GraphParametrization.lean, Area.lean and TotalArea.lean by Ziyang Qin and
the DifferentialGeometry contributors (Geometry/Metric/Sphere/Round,
revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342).
This version handles the three-dimensional graph, its radial integral and
the null equator of the unit sphere in real four-space.
-/










/-! # Riemannian volume of the round unit three-sphere

We parametrize either open hemisphere by orthogonal projection onto the unit
three-ball. Its density relative to Euclidean volume is
`1 / sqrt (1 - ‖y‖^2)`. The equator is the smooth image of a Lebesgue-null
sphere in this three-dimensional parameter space.
-/

set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Set Module MeasureTheory
open DifferentialGeometry.Integral.Measure (paramDensity paramGramMatrix paramGramMatrix_apply
  modelHaar riemannianVolumeMeasure)
open scoped _root_.Manifold ContDiff RealInnerProductSpace ENNReal _root_.Topology Matrix

namespace DifferentialGeometry.Geometry.RoundSphereThree

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable {v : E4}

private local instance : MeasurableSpace E3 := borel E3
private local instance : BorelSpace E3 := ⟨rfl⟩

private local instance : MeasurableSpace (sphere (0 : E4) 1) := borel _
private local instance : BorelSpace (sphere (0 : E4) 1) := ⟨rfl⟩

local notation "sphereVolume" =>
  riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : E4) 1)
    (roundMetric (E := E4) (n := 3))

/-! ## The hemisphere as a graph over a three-ball -/

private noncomputable def sphereGraphMap (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : E3) : E4 :=
  (R y : E4) + Real.sqrt (1 - ‖y‖ ^ 2) • v

private noncomputable def sphereGraphCLM (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) : E3 →L[ℝ] E4 :=
  (Submodule.subtypeL (ℝ ∙ v)ᗮ).comp R.toContinuousLinearMap

private theorem sphereGraphMap_inner_base (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : E3) :
    ⟪sphereGraphMap R y, v⟫ = Real.sqrt (1 - ‖y‖ ^ 2) := by
  have h0 : ⟪(R y : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  rw [sphereGraphMap, inner_add_left, h0, zero_add, real_inner_smul_left,
    real_inner_self_eq_norm_mul_norm, hv]
  ring

private theorem sphereGraphMap_norm_sq (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    (y : E3) (hy : ‖y‖ ≤ 1) : ‖sphereGraphMap R y‖ ^ 2 = 1 := by
  have h0 : ⟪(R y : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  have hnorm : ‖(R y : E4)‖ = ‖y‖ := by
    rw [Submodule.norm_coe, R.norm_map]
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have horth : ⟪(R y : E4), Real.sqrt (1 - ‖y‖ ^ 2) • v⟫ = 0 := by
    rw [real_inner_smul_right, h0, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (R y : E4)
    (Real.sqrt (1 - ‖y‖ ^ 2) • v) horth
  have h3 : ‖(R y : E4) + Real.sqrt (1 - ‖y‖ ^ 2) • v‖ ^ 2 =
      ‖(R y : E4)‖ ^ 2 + ‖Real.sqrt (1 - ‖y‖ ^ 2) • v‖ ^ 2 := by nlinarith [h2]
  rw [sphereGraphMap, h3, hnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    hv, mul_one, Real.sq_sqrt h1]
  ring

private theorem hasFDerivAt_sphereGraphMap (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) :
    HasFDerivAt (sphereGraphMap (v := v) R)
      (sphereGraphCLM (v := v) R +
        (((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • innerSL ℝ y))).smulRight v)) y := by
  have h1 : ‖y‖ ^ 2 < 1 := by nlinarith [hy, norm_nonneg y]
  have hne : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith
  have hbase : HasFDerivAt (fun y : E3 => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
  have hsqrt := hbase.sqrt hne
  have hsmul : HasFDerivAt (fun y : E3 => Real.sqrt (1 - ‖y‖ ^ 2) • v)
      (((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • innerSL ℝ y))).smulRight v) y :=
    hsqrt.smul_const v
  exact (ContinuousLinearMap.hasFDerivAt (sphereGraphCLM (v := v) R)).add hsmul

private theorem fderiv_sphereGraphMap_apply (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) (z : E3) :
    fderiv ℝ (sphereGraphMap (v := v) R) y z =
      (R z : E4) + (-(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2))) • v := by
  rw [(hasFDerivAt_sphereGraphMap (v := v) R hy).fderiv]
  have hφpos : 0 < Real.sqrt (1 - ‖y‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
  have hscalar : (1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • ⟪y, z⟫)) =
      -(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
    rw [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
    sphereGraphCLM, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    innerSL_apply_apply]
  change (R z : E4) + ((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • ⟪y, z⟫))) • v =
    (R z : E4) + (-(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2))) • v
  rw [hscalar]

private noncomputable def chartBasis : Module.Basis (Fin 3) ℝ E3 :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))

private noncomputable def sphereGraphGram : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ⟪(chartBasis i : E3), (chartBasis j : E3)⟫

private theorem inner_fderiv_sphereGraphMap (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) (z z' : E3) :
    ⟪fderiv ℝ (sphereGraphMap (v := v) R) y z,
        fderiv ℝ (sphereGraphMap (v := v) R) y z'⟫ =
      ⟪z, z'⟫ + (⟪y, z⟫ * ⟪y, z'⟫) / (1 - ‖y‖ ^ 2) := by
  have h0z : ⟪(R z : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R z).property
  have h1z : ⟪v, (R z : E4)⟫ = 0 := by rw [real_inner_comm, h0z]
  have h0z' : ⟪(R z' : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R z').property
  have h1z' : ⟪v, (R z' : E4)⟫ = 0 := by rw [real_inner_comm, h0z']
  have hRR : ⟪(R z : E4), (R z' : E4)⟫ = ⟪z, z'⟫ := by
    rw [← Submodule.coe_inner (𝕜 := ℝ) (W := (ℝ ∙ v)ᗮ) (R z) (R z')]
    exact R.inner_map_map z z'
  rw [fderiv_sphereGraphMap_apply (v := v) R hy z,
    fderiv_sphereGraphMap_apply (v := v) R hy z']
  have hsq : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [hy, norm_nonneg y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h0z, h1z', hRR, real_inner_self_eq_norm_mul_norm, hv, mul_one, mul_zero,
    zero_add]
  rw [div_eq_mul_inv]
  field_simp
  rw [Real.sq_sqrt hsq]
  ring

/-- The matrix determinant lemma in the form used for the graph metric. -/
private theorem determinant_rank_one (B : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin 3 → ℝ) (k : ℝ) :
    (B + k • Matrix.vecMulVec (Bᵀ *ᵥ c) (Bᵀ *ᵥ c)).det =
      B.det * (1 + k * (dotProduct c (B *ᵥ c))) := by
  have hf : (1 + Matrix.vecMulVec (k • (Bᵀ *ᵥ c)) c) * B =
      B + k • Matrix.vecMulVec (Bᵀ *ᵥ c) (Bᵀ *ᵥ c) := by
    rw [add_mul, one_mul, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      Matrix.smul_vecMulVec]
  rw [← hf, Matrix.det_mul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul]
  rw [smul_eq_mul, Matrix.mulVec_transpose, dotProduct_comm c, ← Matrix.dotProduct_mulVec]
  ring

private def graphDomain : TopologicalSpace.Opens E3 := ⟨ball (0 : E3) 1, isOpen_ball⟩

private theorem mem_graphDomain_iff {y : E3} : y ∈ graphDomain ↔ y ∈ ball (0 : E3) 1 := Iff.rfl

private noncomputable def sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) : E3 → sphere (0 : E4) 1 :=
  fun y => by
    classical
    exact if hy : y ∈ ball (0 : E3) 1 then
      ⟨sphereGraphMap R y, by
        rw [mem_sphere_zero_iff_norm]
        have hle : ‖y‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy)
        have h := sphereGraphMap_norm_sq hv R y hle
        nlinarith [norm_nonneg (sphereGraphMap R y)]⟩
    else ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩

private theorem coe_sphereGraphParametrization (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    (sphereGraphParametrization hv R y : E4) = sphereGraphMap R y := by
  rw [sphereGraphParametrization, dite_eq_left hy]

private theorem contDiffAt_sphereGraphMap (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) :
    ContDiffAt ℝ ∞ (sphereGraphMap (v := v) R) y := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hR : ContDiffAt ℝ ∞ (fun z : E3 => (R z : E4)) y :=
    ((Submodule.subtypeL (ℝ ∙ v)ᗮ).contDiff.comp R.contDiff).contDiffAt
  have hsq : ContDiffAt ℝ ∞ (fun z : E3 => ‖z‖ ^ 2) y := (contDiff_norm_sq ℝ).contDiffAt
  have hsub : ContDiffAt ℝ ∞ (fun z : E3 => 1 - ‖z‖ ^ 2) y := contDiffAt_const.sub hsq
  have hsqrt : ContDiffAt ℝ ∞ (fun z : E3 => Real.sqrt (1 - ‖z‖ ^ 2)) y :=
    hsub.sqrt (by positivity)
  have hsmul : ContDiffAt ℝ ∞ (fun z : E3 => Real.sqrt (1 - ‖z‖ ^ 2) • v) y :=
    hsqrt.smul contDiffAt_const
  exact hR.add hsmul

private theorem sphereGraphMap_mem_sphere (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) :
    sphereGraphMap (v := v) R y ∈ sphere (0 : E4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hle : ‖y‖ ≤ 1 := le_of_lt hy
  have h := sphereGraphMap_norm_sq hv R y hle
  nlinarith [norm_nonneg (sphereGraphMap R y)]

private theorem contMDiff_sphereGraphMap_domain (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E4) ∞ (fun y : graphDomain => sphereGraphMap R (y : E3)) := by
  intro y
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, E4)) (U := graphDomain)
    (f := sphereGraphMap R)).mpr
    ((contDiffAt_sphereGraphMap R (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp y.2))).contMDiffAt)

private theorem contMDiff_sphereGraphPoint_domain (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ (fun y : graphDomain =>
      (⟨sphereGraphMap R (y : E3),
        sphereGraphMap_mem_sphere hv R (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp y.2))⟩ :
          sphere (0 : E4) 1)) :=
  ContMDiff.codRestrict_sphere (n := 3) (contMDiff_sphereGraphMap_domain (v := v) R) _

private theorem contMDiffAt_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : y ∈ graphDomain) :
    ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (sphereGraphParametrization hv R) y := by
  have hcod := contMDiff_sphereGraphPoint_domain hv R
  have heq : (fun z : graphDomain => sphereGraphParametrization hv R (z : E3)) =
      fun z : graphDomain =>
        (⟨sphereGraphMap R (z : E3), sphereGraphMap_mem_sphere hv R
          (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp z.2))⟩ : sphere (0 : E4) 1) := by
    funext z
    rw [sphereGraphParametrization, dite_eq_left (mem_graphDomain_iff.mp z.2)]
  have hsub : ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞
      (fun z : graphDomain => sphereGraphParametrization hv R (z : E3)) ⟨y, hy⟩ := by
    rw [heq]
    exact hcod ⟨y, hy⟩
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E3)) (I' := 𝓡 3) (U := graphDomain)
    (f := sphereGraphParametrization hv R) (x := ⟨y, hy⟩)).mp hsub

private theorem contMDiffOn_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) 1 (sphereGraphParametrization hv R)
      (ball (0 : E3) 1) :=
  fun y hy => ((contMDiffAt_sphereGraphParametrization hv R hy).contMDiffWithinAt).of_le (by simp)

private theorem sphereGraphParametrization_injOn (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    Set.InjOn (sphereGraphParametrization hv R) (ball (0 : E3) 1) := by
  intro y hy y' hy' h
  have hcoe := congrArg (fun w : sphere (0 : E4) 1 => (w : E4)) h
  simp only [coe_sphereGraphParametrization hv R hy,
    coe_sphereGraphParametrization hv R hy'] at hcoe
  have hsq : Real.sqrt (1 - ‖y‖ ^ 2) = Real.sqrt (1 - ‖y'‖ ^ 2) := by
    have := congrArg (fun w : E4 => ⟪w, v⟫) hcoe
    simpa only [sphereGraphMap_inner_base hv R y, sphereGraphMap_inner_base hv R y'] using this
  have hnorm : ‖y‖ = ‖y'‖ := by
    have hle : ‖y‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy)
    have hle' : ‖y'‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy')
    have h1 : 1 - ‖y‖ ^ 2 = 1 - ‖y'‖ ^ 2 := by
      refine (Real.sqrt_inj ?_ ?_).mp hsq <;> nlinarith [norm_nonneg y, norm_nonneg y', hle, hle']
    have h2 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 := by linarith
    nlinarith [norm_nonneg y, norm_nonneg y']
  have hR : (R y : E4) = (R y' : E4) := by
    have h4 : (R y : E4) + Real.sqrt (1 - ‖y‖ ^ 2) • v =
        (R y' : E4) + Real.sqrt (1 - ‖y'‖ ^ 2) • v := hcoe
    rw [hsq] at h4
    exact add_right_cancel h4
  have hRy : R y = R y' := Subtype.ext hR
  exact R.injective hRy

private theorem dIncl_mfderiv_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : ‖y‖ < 1) (z : E3) :
    dIncl (n := 3) (sphereGraphParametrization hv R y)
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y z) =
      fderiv ℝ (sphereGraphMap (v := v) R) y z := by
  have hyU : y ∈ graphDomain := mem_graphDomain_iff.mpr (mem_ball_zero_iff.mpr hy)
  have hdiffΨ : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y :=
    (contMDiffAt_sphereGraphParametrization hv R hyU).mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hdiffι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4)
      (sphereGraphParametrization hv R y) :=
    (contMDiff_coe_sphere (n := 3)).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, E3)) (I' := 𝓡 3) (I'' := 𝓘(ℝ, E4))
    (f := sphereGraphParametrization hv R) (g := ((↑) : sphere (0 : E4) 1 → E4))
    y hdiffι hdiffΨ z
  have hcoe : ((↑) : sphere (0 : E4) 1 → E4) ∘ sphereGraphParametrization hv R
      =ᶠ[𝓝 y] sphereGraphMap (v := v) R := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with w hw
    exact coe_sphereGraphParametrization hv R hw
  rw [mfderiv_eq_fderiv, hcoe.fderiv_eq] at hcomp
  have hkey : dIncl (n := 3) (sphereGraphParametrization hv R y)
      (mfderiv 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y z) =
      mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4)
        (sphereGraphParametrization hv R y)
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y z) := by
    with_unfolding_all rfl
  exact hkey.trans hcomp.symm

private noncomputable def graphBasisIndex : Fin (Module.finrank ℝ E3) ≃ Fin 3 :=
  finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))

private theorem chartBasis_apply_index (i : Fin 3) :
    chartBasis i =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3) (graphBasisIndex.symm i) := by
  rw [chartBasis, graphBasisIndex, Basis.reindex_apply]

private theorem paramGramMatrix_roundMetric_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : ‖y‖ < 1) :
    paramGramMatrix (I := 𝓡 3) (roundMetric (E := E4) (n := 3))
        (sphereGraphParametrization hv R) y =
      Matrix.reindex graphBasisIndex.symm graphBasisIndex.symm
        (sphereGraphGram + (1 - ‖y‖ ^ 2)⁻¹ • Matrix.vecMulVec
          (fun i => ⟪y, (chartBasis i : E3)⟫)
          (fun i => ⟪y, (chartBasis i : E3)⟫)) := by
  ext i j
  rw [paramGramMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, roundMetric_inner,
    dIncl_mfderiv_sphereGraphParametrization hv R hy,
    dIncl_mfderiv_sphereGraphParametrization hv R hy]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, sphereGraphGram,
    Matrix.of_apply, chartBasis_apply_index, Equiv.apply_symm_apply]
  rw [inner_fderiv_sphereGraphMap hv R hy, div_eq_mul_inv]
  ring

/-- The rank-one correction to the Euclidean metric contributes the factor
`1 / sqrt (1 - ‖y‖²)` to its volume density. -/
private theorem paramDensity_roundMetric_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : ‖y‖ < 1) :
    paramDensity (I := 𝓡 3) (roundMetric (E := E4) (n := 3))
        (sphereGraphParametrization hv R) y =
      Real.sqrt sphereGraphGram.det * Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹) := by
  let b := chartBasis
  let c := b.repr y
  have hw : (fun i : Fin 3 => ⟪y, (chartBasis i : E3)⟫) = sphereGraphGramᵀ *ᵥ c := by
    funext i
    change ⟪y, b i⟫ = ∑ j, sphereGraphGram j i * c j
    conv_lhs => rw [← b.sum_repr y]
    simp only [sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hc : c ⬝ᵥ (sphereGraphGram *ᵥ c) = ‖y‖ ^ 2 := by
    have hw' : sphereGraphGram *ᵥ c = fun i => ⟪y, b i⟫ := by
      have hs : sphereGraphGram = sphereGraphGramᵀ := by
        ext i j
        exact real_inner_comm (b j) (b i)
      rw [hs]
      exact hw.symm
    rw [hw', ← real_inner_self_eq_norm_sq y]
    change ∑ i, c i * ⟪y, b i⟫ = ⟪y, y⟫
    calc ∑ i, c i * ⟪y, b i⟫ = ⟪y, ∑ i, c i • b i⟫ := by
          rw [inner_sum]; simp only [real_inner_smul_right]
      _ = ⟪y, y⟫ := congrArg (fun z : E3 => ⟪y, z⟫) (b.sum_repr y)
  have hk : 1 + (1 - ‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
    have hne : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg y]
    field_simp
    ring
  rw [paramDensity, paramGramMatrix_roundMetric_sphereGraphParametrization hv R hy,
    Matrix.det_reindex_self, hw, determinant_rank_one, hc, hk]
  exact Real.sqrt_mul' _ (inv_nonneg.mpr (by nlinarith [norm_nonneg y]))

private theorem sphereGraphGram_eq_reindex_chartModelBasis :
    sphereGraphGram = Matrix.reindex graphBasisIndex graphBasisIndex
      (Matrix.of fun i j =>
        ⟪(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 i : E3),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 j : E3)⟫) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, sphereGraphGram, Matrix.of_apply,
    Matrix.of_apply, chartBasis_apply_index, chartBasis_apply_index]

private theorem volume_eq_smul_modelHaar :
    (volume : Measure E3) =
      ENNReal.ofReal (Real.sqrt sphereGraphGram.det) • modelHaar (E := E3) := by
  have hdet : (Matrix.det (Matrix.of fun i j =>
      ⟪(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 i : E3),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 j : E3)⟫)) =
      sphereGraphGram.det := by
    rw [sphereGraphGram_eq_reindex_chartModelBasis, Matrix.det_reindex_self]
  have h := DifferentialGeometry.Integral.Measure.addHaar_withDensity_sqrt_det_gramMatrix_eq_volume
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3)
  rw [← h, modelHaar, withDensity_const, hdet]

private theorem riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq
    (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : E4) 1)
        (roundMetric (E := E4) (n := 3)) (sphereGraphParametrization hv R '' ball (0 : E3) 1) =
      ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
        ∂(volume : Measure E3) := by
  rw [DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_image_eq
    (I := 𝓡 3) (M := sphere (0 : E4) 1)
    (roundMetric (E := E4) (n := 3)) isOpen_ball measurableSet_ball (Subset.rfl)
    (contMDiffOn_sphereGraphParametrization hv R) (sphereGraphParametrization_injOn hv R)]
  calc ∫⁻ y in ball (0 : E3) 1,
        ENNReal.ofReal (paramDensity (I := 𝓡 3) (roundMetric (E := E4) (n := 3))
          (sphereGraphParametrization hv R) y) ∂modelHaar (E := E3)
      = ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt sphereGraphGram.det) *
          ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹)) ∂modelHaar (E := E3) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [paramDensity_roundMetric_sphereGraphParametrization hv R (mem_ball_zero_iff.mp hy),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = ENNReal.ofReal (Real.sqrt sphereGraphGram.det) *
          ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
            ∂modelHaar (E := E3) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
          ∂(volume : Measure E3) := by
        rw [volume_eq_smul_modelHaar, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-! ## Integration of the radial density

In polar coordinates the three-ball contributes the radial weight `r²`.
Substituting `r = sin θ` turns the radial integral into the integral of
`sin² θ` from zero to `π / 2`.
-/

private theorem integral_Ioi_tangentDensity :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹) = Real.pi / 4 := by
  have hderiv : ∀ x ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt Real.sin (Real.cos x) x := fun x _ => Real.hasDerivAt_sin x
  have hcos : ∀ x ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ Real.cos x := by
    intro x hx
    rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hx
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos)
    (g := fun u : ℝ => u ^ 2 * Real.sqrt ((1 - u ^ 2)⁻¹))
    Real.continuous_sin.continuousOn hderiv hcos
  have hleft : ∫ x in (0 : ℝ)..Real.pi / 2,
        ((fun u : ℝ => u ^ 2 * Real.sqrt ((1 - u ^ 2)⁻¹)) ∘ Real.sin) x * Real.cos x =
      ∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ∀ᵐ x : ℝ, x ≠ Real.pi / 2 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hnull] with x hxne hxI
    simp only [Function.comp_apply]
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hxI
    have hx0 : 0 < x := hxI.1
    have hxlt : x < Real.pi / 2 := lt_of_le_of_ne hxI.2 hxne
    have hpos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx0, Real.pi_pos], hxlt⟩
    have hsq : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
      have := Real.sin_sq_add_cos_sq x
      linarith
    rw [hsq, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
    field_simp
  rw [hleft, integral_sin_sq, Real.cos_zero, Real.cos_pi_div_two, Real.sin_zero,
    Real.sin_pi_div_two] at hsub
  have hIoi : ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹) =
      ∫ y in (0 : ℝ)..1, y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹) := by
    rw [intervalIntegral.integral_of_le (f := fun y : ℝ => y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹))
        (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      by_cases hy1 : y ∈ Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy1]
      · rw [Set.indicator_of_notMem hy1]
        have hge : 1 ≤ y := le_of_not_gt fun hlt => hy1 ⟨hy, hlt.le⟩
        have hneg : 1 - y ^ 2 ≤ 0 := by nlinarith
        rw [Real.sqrt_eq_zero_of_nonpos (inv_nonpos.mpr hneg), mul_zero]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
      intro hmem
      exact hy (Ioc_subset_Ioi_self hmem)
  rw [hIoi, ← hsub]
  ring

private noncomputable def tangentProfile : ℝ → ℝ :=
  fun r => if r < 1 then Real.sqrt ((1 - r ^ 2)⁻¹) else 0

private theorem tangentProfile_apply_of_lt {r : ℝ} (hr : r < 1) :
    tangentProfile r = Real.sqrt ((1 - r ^ 2)⁻¹) := ite_eq_left hr

private theorem tangentProfile_apply_of_ge {r : ℝ} (hr : 1 ≤ r) : tangentProfile r = 0 :=
  ite_eq_right (not_lt.mpr hr)

private theorem tangentProfile_mul_eq (r : ℝ) :
    r ^ 2 * tangentProfile r = r ^ 2 * Real.sqrt ((1 - r ^ 2)⁻¹) := by
  by_cases h : r < 1
  · rw [tangentProfile_apply_of_lt h]
  · rw [tangentProfile_apply_of_ge (le_of_not_gt h)]
    rcases eq_or_lt_of_le (le_of_not_gt h) with h1 | h1
    · rw [← h1]
      simp
    · have hneg : (1 - r ^ 2)⁻¹ ≤ 0 := inv_nonpos.mpr (by nlinarith)
      rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]

private theorem tangentProfile_nonneg (r : ℝ) : 0 ≤ tangentProfile r := by
  by_cases h : r < 1
  · rw [tangentProfile_apply_of_lt h]
    exact Real.sqrt_nonneg _
  · rw [tangentProfile_apply_of_ge (le_of_not_gt h)]

private theorem tangentProfile_measurable : Measurable tangentProfile := by
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  fun_prop

private theorem integral_tangentProfile :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * tangentProfile y = Real.pi / 4 := by
  rw [funext tangentProfile_mul_eq]
  exact integral_Ioi_tangentDensity

private theorem integral_tangentProfile_norm :
    ∫ y : E3, tangentProfile ‖y‖ ∂(volume : Measure E3) = Real.pi ^ 2 := by
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) tangentProfile]
  have hball : (volume : Measure E3).real (ball (0 : E3) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, InnerProductSpace.volume_ball_of_dim_odd
      (k := 1) (by simp : finrank ℝ E3 = 2 * 1 + 1) (0 : E3) 1]
    norm_num [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  rw [hball, finrank_euclideanSpace_fin]
  change (3 : ℕ) • ((Real.pi * 4 / 3) • (∫ y in Ioi (0 : ℝ), y ^ 2 * tangentProfile y)) = _
  rw [integral_tangentProfile]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem lintegral_sphereGraphDensity_eq :
    ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
        ∂(volume : Measure E3) = ENNReal.ofReal (Real.pi ^ 2) := by
  have hpoint : ∀ y : E3, (ball (0 : E3) 1).indicator
      (fun y : E3 => ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))) y =
      ENNReal.ofReal (tangentProfile ‖y‖) := by
    intro y
    by_cases hy : y ∈ ball (0 : E3) 1
    · rw [Set.indicator_of_mem hy,
        tangentProfile_apply_of_lt (mem_ball_zero_iff.mp hy)]
    · have hge : 1 ≤ ‖y‖ := by
        rw [mem_ball_zero_iff, not_lt] at hy
        exact hy
      rw [Set.indicator_of_notMem hy, tangentProfile_apply_of_ge hge, ENNReal.ofReal_zero]
  have hind : (fun y : E3 => (ball (0 : E3) 1).indicator
        (fun y : E3 => ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))) y) =
      fun y : E3 => ENNReal.ofReal (tangentProfile ‖y‖) := funext hpoint
  rw [← lintegral_indicator measurableSet_ball, hind]
  have hnonneg : 0 ≤ᵐ[volume] fun y : E3 => tangentProfile ‖y‖ :=
    Filter.Eventually.of_forall fun y => tangentProfile_nonneg ‖y‖
  have hmeas : AEStronglyMeasurable (fun y : E3 => tangentProfile ‖y‖) volume :=
    (tangentProfile_measurable.comp measurable_norm).aestronglyMeasurable
  have h3 := MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas
  rw [integral_tangentProfile_norm] at h3
  have hne : (∫⁻ y : E3, ENNReal.ofReal (tangentProfile ‖y‖) ∂(volume : Measure E3)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h3
    have hpos : 0 < Real.pi ^ 2 := by positivity
    linarith
  rw [← ENNReal.ofReal_toReal hne, h3]

private theorem sphereGraphParametrization_mem_image (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {x : sphere (0 : E4) 1} (hx : 0 < ⟪(x : E4), v⟫) :
    x ∈ sphereGraphParametrization hv R '' ball (0 : E3) 1 := by
  have hxnorm : ‖(x : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  set p : E4 := (x : E4) - ⟪(x : E4), v⟫ • v with hp
  have hpv : ⟪p, v⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hv, mul_one]
    ring
  have hpmem : p ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hpv
  set y : E3 := R.symm ⟨p, hpmem⟩ with hy
  have hRy : (R y : E4) = p := by
    have h1 : R y = (⟨p, hpmem⟩ : (ℝ ∙ v)ᗮ) := R.apply_symm_apply ⟨p, hpmem⟩
    exact congrArg Subtype.val h1
  have hynorm : ‖y‖ = ‖p‖ := by
    rw [← R.norm_map y]
    exact congrArg (fun z : E4 => ‖z‖) hRy
  have hdecomp : (x : E4) = p + ⟪(x : E4), v⟫ • v := by
    rw [hp]
    abel
  have hinner : ⟪p, ⟪(x : E4), v⟫ • v⟫ = 0 := by
    rw [real_inner_smul_right, hpv, mul_zero]
  have hsq : 1 = ‖y‖ ^ 2 + ⟪(x : E4), v⟫ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      p (⟪(x : E4), v⟫ • v) hinner
    rw [← hdecomp] at h
    rw [← hynorm] at h
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one, abs_of_pos hx] at h
    nlinarith [h, hxnorm]
  have hlt : ‖y‖ < 1 := by
    have hpos : 0 < ⟪(x : E4), v⟫ ^ 2 := pow_pos hx 2
    nlinarith [norm_nonneg y]
  have hsqrt : Real.sqrt (1 - ‖y‖ ^ 2) = ⟪(x : E4), v⟫ := by
    have h1 : 1 - ‖y‖ ^ 2 = ⟪(x : E4), v⟫ ^ 2 := by linarith [hsq]
    rw [h1, Real.sqrt_sq hx.le]
  refine ⟨y, mem_ball_zero_iff.mpr hlt, ?_⟩
  refine Subtype.ext ?_
  rw [coe_sphereGraphParametrization hv R (mem_ball_zero_iff.mpr hlt), sphereGraphMap, hRy, hsqrt]
  exact hdecomp.symm

private theorem sphereGraphParametrization_image_subset (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereGraphParametrization hv R '' ball (0 : E3) 1 ⊆
      {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫} := by
  rintro x ⟨y, hy, rfl⟩
  change 0 < ⟪(sphereGraphParametrization hv R y : E4), v⟫
  rw [coe_sphereGraphParametrization hv R hy, sphereGraphMap_inner_base hv R y]
  exact Real.sqrt_pos.mpr (by
    have := mem_ball_zero_iff.mp hy
    nlinarith [norm_nonneg y])

private theorem sphereGraphParametrization_image_eq (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereGraphParametrization hv R '' ball (0 : E3) 1 =
      {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫} :=
  Set.Subset.antisymm (sphereGraphParametrization_image_subset hv R)
    fun _ hx => sphereGraphParametrization_mem_image hv R hx

private theorem openHemisphere_volume (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereVolume {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫} = ENNReal.ofReal (Real.pi ^ 2) := by
  rw [← sphereGraphParametrization_image_eq hv R,
    riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq hv R,
    lintegral_sphereGraphDensity_eq]

/-! ## Gluing the hemispheres along their null equator -/

private theorem coe_ne_zero_of_isometryEquiv {base : sphere (0 : E4) 1}
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) {y : E3} (hy : y ≠ 0) : (R y : E4) ≠ 0 := by
  intro h
  have hzero : R y = 0 := Subtype.ext h
  exact hy (R.injective (by simpa using hzero))

private def equatorialDirection (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) : E3 → sphere (0 : E4) 1 :=
  fun y => DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E4)

private theorem contMDiffOn_equatorialDirection (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) :
    ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) ∞ (equatorialDirection base R) ({0}ᶜ : Set E3) := by
  have hR : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E4) ∞ (fun y : E3 => (R y : E4)) ({0}ᶜ : Set E3) :=
    ((Submodule.subtypeL (ℝ ∙ (base : E4))ᗮ).contDiff.comp R.contDiff).contDiffOn.contMDiffOn
  have hsd := DifferentialGeometry.Topology.Manifold.contMDiffOn_sphereDirection
    (E := E4) (n := 3) base
  have hmaps : ({0}ᶜ : Set E3) ⊆ (fun y : E3 => (R y : E4)) ⁻¹' ({0}ᶜ : Set E4) :=
    fun y hy => coe_ne_zero_of_isometryEquiv R (Set.mem_compl_singleton_iff.mp hy)
  exact (hsd.comp hR hmaps).congr (fun y _ => rfl)

private theorem equatorialDirection_image_eq (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) :
    equatorialDirection base R '' sphere (0 : E3) 1 =
      {x : sphere (0 : E4) 1 | ⟪(x : E4), (base : E4)⟫ = 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hyne : y ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
    have hRy : (R y : E4) ≠ 0 := coe_ne_zero_of_isometryEquiv R hyne
    change ⟪(DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E4) : E4),
      (base : E4)⟫ = 0
    rw [DifferentialGeometry.Topology.Manifold.coe_sphereDirection base hRy,
      real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property, mul_zero]
  · intro hx
    have hp : (x : E4) ∈ (ℝ ∙ (base : E4))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx
    have hx1 : ‖(x : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    refine ⟨R.symm ⟨(x : E4), hp⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have hnorm : ‖R.symm ⟨(x : E4), hp⟩‖ = ‖(x : E4)‖ := by
        simp [(R.symm).norm_map ⟨(x : E4), hp⟩]
      rw [hnorm, hx1]
    · apply Subtype.ext
      have hRy : (R (R.symm ⟨(x : E4), hp⟩) : E4) = (x : E4) :=
        congrArg Subtype.val (R.apply_symm_apply ⟨(x : E4), hp⟩)
      have hne : (R (R.symm ⟨(x : E4), hp⟩) : E4) ≠ 0 := by
        rw [hRy]; intro h; rw [h, norm_zero] at hx1; norm_num at hx1
      simp only [equatorialDirection]
      rw [DifferentialGeometry.Topology.Manifold.coe_sphereDirection base hne, hRy, hx1,
        inv_one, one_smul]

private theorem riemannianVolumeMeasure_roundMetric_equator_eq_zero (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : E4) 1) (roundMetric (E := E4) (n := 3))
      {x : sphere (0 : E4) 1 | ⟪(x : E4), (base : E4)⟫ = 0} = 0 := by
  have hKU : sphere (0 : E3) 1 ⊆ ({0}ᶜ : Set E3) := by
    intro y hy h
    have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    rw [h, norm_zero] at hn
    norm_num at hn
  have hf : ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) 1 (equatorialDirection base R)
      ({0}ᶜ : Set E3) :=
    (contMDiffOn_equatorialDirection base R).of_le (by simp)
  have hbound := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_image_le_of_isCompact
    (I := 𝓡 3) (M := sphere (0 : E4) 1) (roundMetric (E := E4) (n := 3))
    (f := equatorialDirection base R) (U := {0}ᶜ) (K := sphere (0 : E3) 1)
    isOpen_compl_singleton (isCompact_sphere _ _) hKU hf
  have hnull : modelHaar (sphere (0 : E3) 1) = 0 := Measure.addHaar_sphere _ _ _
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure] at hbound
  rw [← equatorialDirection_image_eq base R]
  exact le_antisymm hbound zero_le

private noncomputable def roundSphereBasis : OrthonormalBasis (Fin 4) ℝ E4 :=
  (stdOrthonormalBasis ℝ E4).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)))

private noncomputable def roundSphereBasePoint : sphere (0 : E4) 1 :=
  ⟨roundSphereBasis 0, mem_sphere_zero_iff_norm.mpr (roundSphereBasis.orthonormal.1 0)⟩

private noncomputable def sphereFrameFor (v : E4) (hv : v ≠ 0) :
    E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
  ((stdOrthonormalBasis ℝ ((ℝ ∙ v)ᗮ)).reindex
    (finCongr (by rw [finrank_normal hv, finrank_euclideanSpace_fin]))).repr.symm

private theorem riemannianVolumeMeasure_roundMetric_sphere_univ_eq_of_frame {v : E4}
    (hv : ‖v‖ = 1) (hv' : ‖(-v : E4)‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (R' : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (-v : E4))ᗮ) :
    sphereVolume (univ : Set (sphere (0 : E4) 1)) = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  have hAeq := openHemisphere_volume hv R
  have hBeq := openHemisphere_volume hv' R'
  have hCeq : sphereVolume {x : sphere (0 : E4) 1 | ⟪(x : E4), v⟫ = 0} = 0 :=
    riemannianVolumeMeasure_roundMetric_equator_eq_zero
      ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ R
  let upper := {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫}
  let lower := {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), -v⟫}
  let equator := {x : sphere (0 : E4) 1 | ⟪(x : E4), v⟫ = 0}
  have hneg (x : sphere (0 : E4) 1) : x ∈ lower ↔ ⟪(x : E4), v⟫ < 0 := by
    change 0 < ⟪(x : E4), -v⟫ ↔ _
    rw [inner_neg_right, neg_pos]
  have hcover : (upper ∪ lower) ∪ equator = univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases lt_trichotomy ⟪(x : E4), v⟫ 0 with h | h | h
    · exact Or.inl (Or.inr ((hneg x).mpr h))
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj : Disjoint upper lower := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_gt ((hneg x).mp hy)) hx
  have hdiseq : Disjoint (upper ∪ lower) equator := by
    apply Set.disjoint_left.mpr
    intro x hx he
    have hzero : ⟪(x : E4), v⟫ = 0 := he
    obtain hup | hlo := hx
    · exact (ne_of_gt hup) hzero
    · exact (ne_of_lt ((hneg x).mp hlo)) hzero
  have hmLower : MeasurableSet lower :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  have hmEquator : MeasurableSet equator :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [← hcover, measure_union hdiseq hmEquator, measure_union hdisj hmLower, hAeq, hBeq,
    hCeq, add_zero, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  ring

/-- The Riemannian volume of the induced round unit three-sphere in real four-space. -/
theorem riemannianVolumeMeasure_roundMetric_univ :
    riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) univ =
        ENNReal.ofReal (2 * Real.pi ^ 2) := by
  have hv : ‖((roundSphereBasePoint : E4))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp roundSphereBasePoint.property
  have hvne : (roundSphereBasePoint : E4) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hv' : ‖(-(roundSphereBasePoint : E4))‖ = 1 := by rw [norm_neg]; exact hv
  have hvne' : (-(roundSphereBasePoint : E4)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv'; norm_num at hv'
  exact riemannianVolumeMeasure_roundMetric_sphere_univ_eq_of_frame hv hv'
    (sphereFrameFor _ hvne) (sphereFrameFor _ hvne')

/-- The same exact volume, expressed as a real number. -/
theorem riemannianVolumeMeasure_roundMetric_univ_real :
    (riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))).real univ = 2 * Real.pi ^ 2 := by
  rw [Measure.real_def, riemannianVolumeMeasure_roundMetric_univ,
    ENNReal.toReal_ofReal (by positivity)]

end DifferentialGeometry.Geometry.RoundSphereThree

/- License of the adapted DifferentialGeometry source.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

end

end

section

/-! # Riemannian volume on a finite round quotient

A smooth local section of the sphere projection selects one open sheet.
The finite orthogonal action translates this sheet to all other sheets,
and the metric descent identity makes each restriction isometric. The argument
applies to the projection and descended metric in `RoundSphereQuotient`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Metric Module Set Function TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

private local instance (D : RoundSphereQuotient E n) : MeasurableSpace D.Q := borel D.Q
private local instance (D : RoundSphereQuotient E n) : BorelSpace D.Q := ⟨rfl⟩

private local instance : MeasurableSpace (sphere (0 : E) 1) := borel _
private local instance : BorelSpace (sphere (0 : E) 1) := ⟨rfl⟩

private def sheet (D : RoundSphereQuotient E n) (x : D.Q) (γ : D.Γ) :
    Opens (sphere (0 : E) 1) :=
  ⟨(sphereDiffeo (n := n) (D.ρ γ)) ⁻¹' (D.sectionAt x).sphereNeighborhood,
    (D.sectionAt x).sphereNeighborhood.isOpen.preimage (sphereDiffeo _).continuous⟩

private def sheetDiffeo (D : RoundSphereQuotient E n) (x : D.Q) (γ : D.Γ) :
    sheet D x γ ≃ₘ⟮𝓡 n, 𝓡 n⟯ (D.sectionAt x).baseNeighborhood :=
  (DifferentialGeometry.Manifold.Diffeomorph.preimage
    (sphereDiffeo (n := n) (D.ρ γ)) (D.sectionAt x).sphereNeighborhood).trans
    (D.sectionAt x).localSection.symm

private theorem proj_on_section_range (D : RoundSphereQuotient E n) (x : D.Q)
    (z : (D.sectionAt x).sphereNeighborhood) :
    ((D.sectionAt x).localSection.symm z : D.Q) = D.proj z := by
  have h := (D.sectionAt x).proj_localSection ((D.sectionAt x).localSection.symm z)
  rw [Diffeomorph.apply_symm_apply] at h
  exact h.symm

private theorem sheetDiffeo_apply (D : RoundSphereQuotient E n) (x : D.Q) (γ : D.Γ)
    (z : sheet D x γ) : (sheetDiffeo D x γ z : D.Q) = D.proj z :=
  (proj_on_section_range D x _).trans (D.proj_smul γ z)

private theorem preimage_eq_union_sheets (D : RoundSphereQuotient E n) (x : D.Q) :
    D.proj ⁻¹' ((D.sectionAt x).baseNeighborhood : Set D.Q) =
      ⋃ γ : D.Γ, (sheet D x γ : Set (sphere (0 : E) 1)) := by
  ext z
  constructor
  · intro hz
    let y := (D.sectionAt x).localSection ⟨D.proj z, hz⟩
    obtain ⟨γ, he⟩ := D.proj_eq_imp z y ((D.sectionAt x).proj_localSection ⟨D.proj z, hz⟩).symm
    refine mem_iUnion.mpr ⟨γ, ?_⟩
    change sphereDiffeo (D.ρ γ) z ∈ (D.sectionAt x).sphereNeighborhood
    rw [he]
    exact y.prop
  · intro hz
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hz
    change D.proj z ∈ (D.sectionAt x).baseNeighborhood
    rw [← sheetDiffeo_apply D x γ ⟨z, hγ⟩]
    exact (sheetDiffeo D x γ ⟨z, hγ⟩).prop

private theorem disjoint_sheets (D : RoundSphereQuotient E n) (x : D.Q) :
    Pairwise fun γ δ : D.Γ =>
      Disjoint (sheet D x γ : Set (sphere (0 : E) 1)) (sheet D x δ) := by
  intro γ δ hne
  apply Set.disjoint_left.mpr
  intro z hzγ hzδ
  let y : (D.sectionAt x).sphereNeighborhood := ⟨γ • z, hzγ⟩
  let w : (D.sectionAt x).sphereNeighborhood := ⟨δ • z, hzδ⟩
  have h : (D.sectionAt x).localSection.symm y = (D.sectionAt x).localSection.symm w := by
    apply Subtype.ext
    rw [proj_on_section_range, proj_on_section_range]
    exact (D.proj_smul γ z).trans (D.proj_smul δ z).symm
  have heq : γ • z = δ • z := congrArg Subtype.val ((D.sectionAt x).localSection.symm.injective h)
  have hfix : (δ⁻¹ * γ) • z = z := by rw [mul_smul, heq, inv_smul_smul]
  exact hne (inv_mul_eq_one.mp (D.action_free _ z hfix)).symm

private theorem metric_on_sheet (D : RoundSphereQuotient E n)
    (V : Opens (sphere (0 : E) 1)) (U : Opens D.Q) (e : V ≃ₘ⟮𝓡 n, 𝓡 n⟯ U)
    (he : ∀ z : V, (e z : D.Q) = D.proj z) :
    (roundMetric (E := E) (n := n)).restrictOpen V =
      Diffeomorph.pullbackMetric (D.gQuot.restrictOpen U) e := by
  have hfun : (Subtype.val : U → D.Q) ∘ e = D.proj ∘ (Subtype.val : V → sphere (0 : E) 1) :=
    funext he
  have hd (z : V) : mfderiv (𝓡 n) (𝓡 n) e z = mfderiv (𝓡 n) (𝓡 n) D.proj z.val := by
    have hc : mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : U → D.Q) ∘ e) z =
        mfderiv (𝓡 n) (𝓡 n) (D.proj ∘ (Subtype.val : V → sphere (0 : E) 1)) z := by
      rw [hfun]
    rw [mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
      (e.contMDiff.mdifferentiableAt (by decide)), mfderiv_subtype_val,
      mfderiv_comp z (D.proj_smooth.mdifferentiableAt (by decide))
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)),
      mfderiv_subtype_val] at hc
    exact hc
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner, hd, he]
  exact (D.gQuot_inner_proj z.val v w).symm

/-- The projection from the unit sphere pushes Riemannian volume forward to
the volume of its descended round metric times the order of its free action. -/
theorem map_riemannianVolumeMeasure_proj (D : RoundSphereQuotient E n) :
    Measure.map D.proj (riemannianVolumeMeasure (𝓡 n) _ (roundMetric (E := E) (n := n))) =
      (Nat.card D.Γ : ℝ≥0∞) • riemannianVolumeMeasure (𝓡 n) D.Q D.gQuot := by
  classical
  let W (x : D.Q) := (D.sectionAt x).baseNeighborhood
  have hcover : (univ : Set D.Q) ⊆ ⋃ x : D.Q, (W x : Set D.Q) :=
    fun x _ => mem_iUnion.mpr ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩
  have hcompact : IsCompact (univ : Set D.Q) := by
    rw [← D.proj_surjective.range_eq]
    exact isCompact_range D.proj_smooth.continuous
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover _ (fun x => (W x).isOpen) hcover
  let labels := (Finite.equivFin D.Γ).symm
  refine RicciFlow.FiniteCoverVolume.pushforward_volume_of_finite_cover (Nat.card D.Γ)
    D.gQuot (roundMetric (E := E) (n := n)) D.proj D.proj_smooth.continuous
    (fun j : t => W j.val) ?_ (fun j k => sheet D j.val (labels k)) ?_ ?_
    (fun j k => sheetDiffeo D j.val (labels k)) (fun j k => sheetDiffeo_apply D j.val (labels k))
    (fun j k => metric_on_sheet D _ _ _ (sheetDiffeo_apply D j.val (labels k)))
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, hy⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hyt, hz⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hz⟩
  · intro j
    rw [preimage_eq_union_sheets D j.val]
    exact (labels.surjective.iUnion_comp fun γ => (sheet D j.val γ : Set (sphere (0 : E) 1))).symm
  · intro j k l hkl
    exact disjoint_sheets D j.val (fun h => hkl (labels.injective h))
-- End of map_riemannianVolumeMeasure_proj

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The real volume of the actual descended metric on a spherical three-manifold. -/
theorem real_volume_unit_three (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3) :
    (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ = 2 * Real.pi ^ 2 / Nat.card D.Γ := by
  have h := congrArg (fun μ : Measure D.Q => μ univ) D.map_riemannianVolumeMeasure_proj
  rw [Measure.map_apply D.proj_smooth.continuous.measurable MeasurableSet.univ,
    preimage_univ, RoundSphereThree.riemannianVolumeMeasure_roundMetric_univ,
    Measure.smul_apply, smul_eq_mul] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [Measure.real_def, eq_div_iff (by exact_mod_cast Nat.card_pos.ne')]
  rw [mul_comm]
  exact hreal.symm
-- End of real_volume_unit_three

/-- For a covering sphere of radius a, the quotient volume is the unit
three-sphere volume times a cubed divided by the order of the deck group. -/
theorem real_volume_radius_three (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3)
    {a : ℝ} (ha : 0 < a) :
    (riemannianVolumeMeasure (𝓡 3) D.Q (scaleMetric (a ^ 2) (sq_pos_of_pos ha) D.gQuot)).real
      univ = 2 * Real.pi ^ 2 * a ^ 3 / Nat.card D.Γ := by
  have h := D.real_volume_unit_three
  rw [Measure.real_def] at h ⊢
  rw [volume_scale_apply, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_sq ha.le, h]
  ring
-- End of real_volume_radius_three

end DifferentialGeometry.Geometry.RoundSphereQuotient

namespace DifferentialGeometry.Geometry

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

open DifferentialGeometry.Topology
private abbrev R4 := EuclideanSpace ℝ (Fin 4)

private theorem card_antipodal : Nat.card (↥SphericalSpaceFormGroup.antipodal.group) = 2 := by
  let A : R4 ≃ₗᵢ[ℝ] R4 := LinearIsometryEquiv.neg ℝ
  have hne : (1 : R4 ≃ₗᵢ[ℝ] R4) ≠ A := by
    intro he
    have hc := congrArg (fun e : R4 ≃ₗᵢ[ℝ] R4 => (e (EuclideanSpace.single 0 1)) 0) he
    norm_num [A, LinearIsometryEquiv.coe_neg] at hc
  have hset : (SphericalSpaceFormGroup.antipodal.group : Set (R4 ≃ₗᵢ[ℝ] R4)) = {1, A} := by
    ext x
    rfl
  change Nat.card (↑(SphericalSpaceFormGroup.antipodal.group : Set (R4 ≃ₗᵢ[ℝ] R4))) = 2
  rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hne]

/-- The standard round metric descended under the antipodal action has volume π². -/
theorem real_volume_antipodal_three :
    let D := roundSphereQuotientOfSphericalSpaceFormGroup SphericalSpaceFormGroup.antipodal
    (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ = Real.pi ^ 2 := by
  let D := roundSphereQuotientOfSphericalSpaceFormGroup SphericalSpaceFormGroup.antipodal
  have h := D.real_volume_unit_three
  have hd : Nat.card D.Γ = 2 := card_antipodal
  rw [hd] at h
  exact h.trans (by push_cast; ring)
-- End of real_volume_antipodal_three

section ConstantCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In a closed connected three-manifold of constant positive sectional curvature,
the metric and the actual fundamental group determine its total volume. -/
theorem real_volume_of_constant_positive_sectional_curvature
    (hdim : finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (p : M) {K : ℝ} (hK : 0 < K)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = K) :
    (riemannianVolumeMeasure I M g).real univ =
      2 * Real.pi ^ 2 / ((Real.sqrt K) ^ 3 * Nat.card (FundamentalGroup M p)) := by
  have hcurv (x : M) (v w : TangentSpace I x) :
      Curvature.metricRm04StandardAt g x v w w v =
        K * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w) := by
    by_cases hlin : LinearIndependent ℝ ![v, w]
    · have hp := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hlin
      have h := hsec x v w hlin
      rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div] at h
      rw [Riemannian.sectionalCurvatureDenominator_def] at hp
      simpa only [pow_two] using (div_eq_iff hp.ne').mp h
    · have hn : ¬ 0 < Riemannian.sectionalCurvatureDenominator g x v w :=
        fun hp => hlin (Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
          g x v w hp)
      have hz := le_antisymm (not_lt.mp hn)
        (Riemannian.sectionalCurvatureDenominator_nonneg g x v w)
      rw [Riemannian.sectionalCurvatureDenominator_def, pow_two] at hz
      rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hlin, hz, mul_zero]
  obtain ⟨D, e, hiso⟩ :=
    PDE.RicciFlow.Perelman.KappaSolutions.exists_roundSphereQuotient_metric
      (inferInstance : CompactSpace M) (inferInstance : ConnectedSpace M)
      inferInstance hdim g K hK hcurv
  have hmetric : Diffeomorph.pullbackMetricCross D.gQuot e = scaleMetric K hK g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner]
    exact hiso x v w
  have hvolume : (riemannianVolumeMeasure I M (scaleMetric K hK g)).real univ =
      (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ := by
    rw [← hmetric, riemannianVolumeMeasure_pullback_cross, Measure.real_def, Measure.real_def,
      Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ]
  let f := fundamentalGroupMulEquivOfHomotopyEquiv e.toHomeomorph.toHomotopyEquiv p (e p) rfl
  have hc : Nat.card D.Γ = Nat.card (FundamentalGroup M p) :=
    Nat.card_congr
      ((D.fundamentalGroupEquivDeckGroup (e p) (by decide)).toEquiv.trans f.symm.toEquiv)
  rw [D.real_volume_unit_three, hc, Measure.real_def, volume_scale_apply, hdim,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hvolume
  rw [mul_comm _ (Nat.card (FundamentalGroup M p) : ℝ), ← div_div]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact hvolume
-- End of real_volume_of_constant_positive_sectional_curvature

end ConstantCurvature

end DifferentialGeometry.Geometry

end

end

section

/-! # The round curvature selected by preserving the total volume -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.RoundCurvatureScale

open Filter MeasureTheory Set Module
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The volume of a closed connected three-manifold and its fundamental group
give the numerical value of the positive constant curvature of its metric. -/
theorem curvature_of_round_volume (hdim : finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (p : M) {K : ℝ} (hK : 0 < K)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = K) :
    K = (2 * Real.pi ^ 2 /
      (Nat.card (FundamentalGroup M p) * (riemannianVolumeMeasure I M g).real univ)) ^
      (2 / 3 : ℝ) := by
  let μ := riemannianVolumeMeasure I M g
  let d : ℝ := Nat.card (FundamentalGroup M p)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hvol : 0 < μ.real univ := measureReal_univ_pos
  have h := real_volume_of_constant_positive_sectional_curvature hdim g p hK hsec
  change μ.real univ = 2 * Real.pi ^ 2 / (Real.sqrt K ^ 3 * d) at h
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, mul_zero, div_zero] at h
    exact hvol.ne' h
  have he : 2 * Real.pi ^ 2 / (d * μ.real univ) = Real.sqrt K ^ 3 := by
    apply (div_eq_iff (mul_ne_zero hd hvol.ne')).mpr
    have h' := (eq_div_iff (mul_ne_zero (by positivity) hd)).mp h
    linarith only [h']
  change K = (2 * Real.pi ^ 2 / (d * μ.real univ)) ^ (2 / 3 : ℝ)
  rw [he, ← Real.rpow_natCast_mul (Real.sqrt_nonneg K) 3 (2 / 3)]
  norm_num [Real.sq_sqrt hK.le]
-- End of curvature_of_round_volume

/-- If a volume-preserving family converges uniformly in two-sided metric
bounds to a positive constant-curvature metric, its preserved volume fixes
the curvature of the limit on every plane. -/
theorem curvature_of_volume_preserving_limit {J : Type*} {l : Filter J} [l.NeBot]
    (hdim : finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (h : J → SmoothRiemannianMetric I M) (q : J → ℝ) {V : ℝ}
    (hvol : ∀ᶠ i in l, (riemannianVolumeMeasure I M (h i)).real univ = V)
    (hq : Tendsto q l (𝓝 1)) (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : M) (v : TangentSpace I x),
      (h i).inner x v v ≤ q i * g.inner x v v ∧ g.inner x v v ≤ q i * (h i).inner x v v)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = K) (p : M) :
    ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w =
        (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ) := by
  have hlim := RoundLimitVolume.volume_tendsto_of_metric_bounds g h q hq hqpos hbounds univ
  have hV : (riemannianVolumeMeasure I M g).real univ = V :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hvol.mono fun _ h => h.symm))
  intro x v w hvw
  rw [hsec x v w hvw, ← hV]
  exact curvature_of_round_volume hdim g p hK hsec
-- End of curvature_of_volume_preserving_limit

end RicciFlow.RoundCurvatureScale

end

end

section

/-! # The time obtained by integrating the volume scale

A continuous positive speed with a positive limit on the initial half-line
gives an unbounded, strictly increasing accumulated clock. Its inverse takes
every normalized time back to a unique logarithmic time and has the reciprocal
derivative. Extending the speed by its initial value to the negative half-line
lets us use an ordinary order isomorphism of the real line, including a
two-sided derivative for its extension at zero.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set Filter MeasureTheory
open scoped _root_.Topology Interval

/-- Normalized time elapsed since any chosen zero of logarithmic time. -/
def clock (c : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in 0..s, c r

/-- A positive limiting speed bounds the actual speed below on the whole
initial half-line if it is continuous and positive there. -/
theorem exists_clock_speed_lower_bound {c : ℝ → ℝ} {k : ℝ}
    (hc : ContinuousOn c (Ici 0)) (hp : ∀ s ≥ 0, 0 < c s)
    (hk : 0 < k) (hc' : Tendsto c atTop (𝓝 k)) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ≥ 0, b ≤ c s := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hc'.eventually (lt_mem_nhds (by linarith : k / 2 < k)))
  let S := max 0 s
  have hS : 0 ≤ S := le_max_left _ _
  obtain ⟨y, hy, hy'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hS)
    (hc.mono (Icc_subset_Ici_self : Icc 0 S ⊆ Ici 0))
  refine ⟨min (c y) (k / 2), lt_min (hp y hy.1) (half_pos hk), fun r hr => ?_⟩
  by_cases h : r ≤ S
  · exact (min_le_left _ _).trans (hy' ⟨hr, h⟩)
  · exact (min_le_right _ _).trans (hs r ((le_max_right 0 s).trans (le_of_not_ge h))).le

/-- The time change and its inverse. The order isomorphism agrees on all
nonnegative inputs with the integral of the original, unextended speed. -/
theorem exists_clock_orderIso {c : ℝ → ℝ} {k : ℝ}
    (hc : ContinuousOn c (Ici 0)) (hp : ∀ s ≥ 0, 0 < c s)
    (hk : 0 < k) (hc' : Tendsto c atTop (𝓝 k)) :
    ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧ (∀ s ≥ 0, θ s = clock c s) ∧
      (∀ s ≥ 0, HasDerivAt θ (c s) s) ∧
      (∀ τ ≥ 0, HasDerivAt θ.symm (c (θ.symm τ))⁻¹ τ) ∧
      Tendsto θ atTop atTop ∧ Tendsto θ.symm atTop atTop := by
  classical
  let v (s : ℝ) := c (max s 0)
  let F (s : ℝ) := ∫ r in 0..s, v r
  have hv : Continuous v := hc.comp_continuous (continuous_id.max continuous_const)
    (fun s => le_max_right s 0)
  have hd (s : ℝ) : HasDerivAt F (v s) s :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 s)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  obtain ⟨b, hb, hbnd⟩ := exists_clock_speed_lower_bound hc hp hk hc'
  have hm : StrictMono F := strictMono_of_deriv_pos fun s => by
    rw [(hd s).deriv]
    exact hp _ (le_max_right s 0)
  have hlow : Monotone (fun s => F s - b * s) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((hd s).sub ((hasDerivAt_id s).const_mul b)).differentiableAt
    · intro s
      have he : HasDerivAt (fun r => F r - b * r) (v s - b) s := by
        simpa only [Pi.sub_def, id_eq, mul_one] using (hd s).sub ((hasDerivAt_id s).const_mul b)
      rw [he.deriv]
      simpa using sub_nonneg.mpr (hbnd _ (le_max_right s 0))
  have hF0 : F 0 = 0 := by simp [F]
  have hsurj : Function.Surjective F := by
    intro τ
    let R := (|τ| + 1) / b
    have hR : 0 ≤ R := div_nonneg (by positivity) hb.le
    have hbR : b * R = |τ| + 1 := by dsimp only [R]; field_simp
    have h1 := hlow (neg_nonpos.mpr hR)
    have h2 := hlow hR
    change F (-R) - b * (-R) ≤ F 0 - b * 0 at h1
    change F 0 - b * 0 ≤ F R - b * R at h2
    rw [hF0, mul_zero, sub_zero, mul_neg, hbR] at h1
    rw [hF0, mul_zero, sub_zero, hbR] at h2
    exact intermediate_value_univ₂ (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt)
      (continuous_const (y := τ)) (by linarith only [h1, neg_abs_le τ])
      (by linarith only [h2, le_abs_self τ])
  let θ := hm.orderIsoOfSurjective F hsurj
  have hθ0 : θ 0 = 0 := hF0
  have hθd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt θ (c s) s := by
    change HasDerivAt F (c s) s
    simpa only [v, max_eq_left hs] using hd s
  refine ⟨θ, hθ0, ?_, hθd, ?_, θ.tendsto_atTop, θ.symm.tendsto_atTop⟩
  · intro s hs
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact congrArg c (max_eq_left hr.1)
  · intro τ hτ
    have hs : 0 ≤ θ.symm τ := θ.le_iff_le.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
    exact HasDerivAt.of_local_left_inverse θ.symm.continuous.continuousAt
      (hθd _ hs) (hp _ hs).ne' (.of_forall θ.apply_symm_apply)


-- End of exists_clock_orderIso

/-- Finite positive limiting scale also bounds elapsed normalized time above
by a fixed multiple of elapsed logarithmic time. An exponential error in the
latter clock is therefore exponential in the former. -/
theorem exists_clock_linear_upper {c : ℝ → ℝ} {k : ℝ}
    (hc : ContinuousOn c (Ici 0)) (hk : 0 < k) (hc' : Tendsto c atTop (𝓝 k)) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ≥ 0, clock c s ≤ A * s := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hc'.eventually (gt_mem_nhds
    (show k < k + 1 by linarith)))
  let S := max 0 s
  have hS : 0 ≤ S := le_max_left _ _
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS)
    (hc.mono (Icc_subset_Ici_self : Icc 0 S ⊆ Ici 0))
  let A := max (c y) (k + 1)
  have hA : 0 < A := (by linarith only [hk] : 0 < k + 1).trans_le (le_max_right _ _)
  have hb (r : ℝ) (hr : 0 ≤ r) : c r ≤ A := by
    by_cases h : r ≤ S
    · exact (hy ⟨hr, h⟩).trans (le_max_left _ _)
    · exact (hs r ((le_max_right 0 s).trans (le_of_not_ge h))).le.trans (le_max_right _ _)
  refine ⟨A, hA, fun r hr => ?_⟩
  have hci : IntervalIntegrable c MeasureTheory.volume 0 r :=
    (hc.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hi := intervalIntegral.integral_mono_on hr hci (intervalIntegrable_const (c := A))
    (fun z hz => hb z hz.1)
  simpa only [clock, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r A] using hi

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-!
# Actual Ricci-flow volume density and compact first variation

The fixed-reference density evolves by the scalar curvature of the actual
Levi-Civita metric. Compact integration uses the genuine Riemannian measure.
The metric PDE adapter needs regularity only on an open time neighborhood;
the structured solution corollary derives that regularity from `IsSolutionOn`.
All derivatives occur at regular, interior times. No orientation is needed.

The final corollary applies to the Riemannian measure of the entire compact
manifold for any boundaryless model, including a product model.
-/

noncomputable section
open Bundle Set
open scoped _root_.Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates MeasureTheory

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual fixed-reference volume density of an actual Ricci-flow solution. -/
theorem hasDerivAt_riemannianVolumeDensity_of_isSolutionOn [SigmaCompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity q (S.base.metric s) x)
      (-S.scalar t x * riemannianVolumeDensity q (S.base.metric t) x) t := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  have hd := hasDerivAt_chartDensity_of_isSolutionOn S hS ht x hx
  have heq (s : ℝ) : riemannianVolumeDensity q (S.base.metric s) x =
      chartDensity (S.base.metric s) x x / chartDensity q x x :=
    riemannianVolumeDensity_apply_of_mem_chart_source q (S.base.metric s) x
      (mem_chart_source H x)
  simp only [heq]
  exact (hd.div_const (chartDensity q x x)).congr_deriv (by ring)

-- End of hasDerivAt_riemannianVolumeDensity_of_isSolutionOn

/-- Actual local Ricci metric PDE supplies the scalar term in compact first variation. -/
theorem hasDerivAt_riemannianIntegral_of_ricciFlow [I.Boundaryless] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (ht : t ∈ U)
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (g s))
      (∫ x, deriv (fun s => f s x) t - metricScalarAt (g t) x * f t x
        ∂riemannianVolumeMeasure I M (g t)) t := by
  have h := first_var_joint hU ht hg hf
  apply h.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
  ring

/-- The structured actual solution supplies both metric regularity and the PDE. -/
theorem hasDerivAt_riemannianIntegral_of_isSolutionOn [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hUD : U ⊆ D.regular) (ht : t ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (S.base.metric s))
      (∫ x, deriv (fun s => f s x) t - S.scalar t x * f t x
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t := by
  apply hasDerivAt_riemannianIntegral_of_ricciFlow hU ht
    (fun α i j => MetricFamilySmoothOn.chartGramMatrix_contDiffOn
      (G := S.family) hS.smoothMetric hUD α i j) hf
  intro x v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    metricDerivAt S hS ⟨t, hUD ht⟩ x v w

-- End of hasDerivAt_riemannianIntegral_of_isSolutionOn

/-- The actual total Riemannian volume has derivative minus the integral of
scalar curvature. This applies to arbitrary real finite-dimensional models. -/
theorem hasDerivAt_real_volume_of_ricci_flow [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ)
      (-(∫ x, S.scalar t x ∂riemannianVolumeMeasure I M (S.base.metric t))) t := by
  have h := hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht
    (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  simpa only [deriv_const, zero_sub, mul_one, integral_neg, integral_const,
    Measure.restrict_univ, smul_eq_mul, Measure.real_def] using h
-- End of hasDerivAt_real_volume_of_ricci_flow

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # The volume-normalized Ricci equation on a fixed pair of vectors -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Differentiating the volume factor along ordinary Ricci flow gives
a′ = (2/n) a times the spatial average of the original scalar curvature. -/
theorem factor_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ s : ℝ} (hV : 0 < V₀) (hs : s ∈ D.regular) :
    HasDerivAt (fun r => factor V₀ (S.base.metric r))
      ((2 / (Module.finrank ℝ E : ℝ)) * factor V₀ (S.base.metric s) *
        averageScalar (S.base.metric s)) s := by
  let V (r : ℝ) := volume (S.base.metric r)
  let avg := averageScalar (S.base.metric s)
  let e : ℝ := 2 / (Module.finrank ℝ E : ℝ)
  have hv : 0 < V s := volume_pos _
  have hvol : HasDerivAt V (-avg * V s) s := by
    have h := hasDerivAt_real_volume_of_ricci_flow S hS hs
    apply h.congr_deriv
    dsimp only [avg, averageScalar, V]
    change -(∫ x, S.scalar s x ∂_) = -((∫ x, S.scalar s x ∂_) / volume _) * volume _
    rw [neg_mul, div_mul_cancel₀ _ hv.ne']
  have hq : HasDerivAt (fun r => V₀ / V r) ((V₀ / V s) * avg) s := by
    apply ((hasDerivAt_const s V₀).div hvol hv.ne').congr_deriv
    field_simp [hv.ne']
    ring
  have hpos : 0 < V₀ / V s := div_pos hV hv
  have hpow := hq.rpow_const (p := e) (Or.inl hpos.ne')
  apply hpow.congr_deriv
  change V₀ / V s * avg * e * (V₀ / V s) ^ (e - 1) = e * (V₀ / V s) ^ e * avg
  rw [Real.rpow_sub hpos, Real.rpow_one]
  field_simp [hpos.ne']
-- End of factor_hasDerivAt

/-- In normalized time the metric has constant prescribed volume and
its velocity is −2 Ric + (2/n) times its own mean scalar curvature times
the metric. The inverse clock is evaluated at any regular observation. -/
theorem normalized_metric_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ s τ : ℝ} (hV : 0 < V₀) (hs : s ∈ D.regular)
    {θ : ℝ → ℝ} (hθs : θ τ = s)
    (hθ : HasDerivAt θ (factor V₀ (S.base.metric s))⁻¹ τ) (x : M) (v w : TangentSpace I x) :
    let g := metric V₀ hV (S.base.metric s)
    HasDerivAt (fun r => (metric V₀ hV (S.base.metric (θ r))).inner x v w)
      (-2 * metricRicciAt g x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar g * g.inner x v w) τ := by
  let g := S.base.metric s
  let a := factor V₀ g
  have ha : 0 < a := factor_pos hV g
  have hf := factor_hasDerivAt S hS hV hs
  have hg : HasDerivAt (fun r => (S.base.metric r).inner x v w)
      (-2 * metricRicciAt g x (vec2 v w)) s :=
    (hS.equation ⟨s, hs⟩ x v w).hasDerivAt (D.regular_mem_nhds hs)
  have hder : HasDerivAt (fun r => factor V₀ (S.base.metric r) * (S.base.metric r).inner x v w)
      ((2 / (Module.finrank ℝ E : ℝ)) * a * averageScalar g * g.inner x v w +
        a * (-2 * metricRicciAt g x (vec2 v w))) (θ τ) := by
    rw [hθs]
    exact hf.mul hg
  refine (hder.comp τ hθ).congr_deriv ?_
  simp only [metric, metricRicciAt_scaleMetric, averageScalar_scale, scaleMetric_inner]
  change ((2 / (Module.finrank ℝ E : ℝ)) * a * averageScalar g * g.inner x v w +
    a * (-2 * metricRicciAt g x (vec2 v w))) * a⁻¹ =
    -2 * metricRicciAt g x (vec2 v w) +
      (2 / (Module.finrank ℝ E : ℝ)) * (a⁻¹ * averageScalar g) * (a * g.inner x v w)
  field_simp [ha.ne']
  ring
-- End of normalized_metric_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # The volume-normalized metric obtained from the extinction-scale limit -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold
open SolutionOn
open scoped _root_.Topology _root_.Manifold ContDiff Interval

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

private theorem tendsto_duration_rpow {α : ℝ} (hα : 0 < α) (T : ℝ) :
    Tendsto (fun t => (T - t) ^ α) (𝓝[<] T) (𝓝 0) := by
  have ht' : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id
  have ht : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub ht'
  simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using
    ((Real.continuous_rpow_const hα.le).continuousAt (x := 0)).tendsto.comp ht

include hT hM hpos hD in
/-- The actual starting-volume-normalized metrics on the original manifold
converge smoothly, with a positive power rate in the remaining time at each
spatial order. The same limiting metric has the initial total volume and the
sectional curvature selected by that volume and the fundamental group. -/
theorem hamilton_volume_normalized_round_limit_original_clock :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := VolumeNormalization.volume g₀
    let hV : 0 < V := VolumeNormalization.volume_pos _
    ∃ N ref : SmoothRiemannianMetric I M, ∃ β : ℝ, 0 < β ∧
      VolumeNormalization.volume N = V ∧
      (∀ (p x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
        sectionalCurvature N x u v =
          (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ)) ∧
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ x,
        metricDerivNorm j (VolumeNormalization.metric V hV (P.S.base.metric t)) N ref x ≤
          C * (T - t) ^ (β / 2 ^ j) := by
  classical
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  let V := VolumeNormalization.volume g₀
  have hV : 0 < V := VolumeNormalization.volume_pos _
  have hd : 0 < Module.finrank ℝ E := hM.2.2.2 ▸ (by decide : 0 < 3)
  obtain ⟨L, ref, β, hβ, hplane, hL⟩ :=
    hamilton_remainingTime_round_metric_original_clock P hT hM hpos hD
  let N := VolumeNormalization.metric V hV L
  let G (t : ℝ) := if h : 0 < T - t then
      scaleMetric (T - t)⁻¹ (inv_pos.mpr h) (P.S.base.metric t) else L
  let γ (j : ℕ) := β / 2 ^ j
  let e (j : ℕ) (t : ℝ) := (T - t) ^ (γ j)
  have hγ (j : ℕ) : 0 < γ j := by dsimp only [γ]; positivity
  have hIn : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  have herrors (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝[<] T, ∀ x,
      metricDerivNorm j (G t) L ref x ≤ A * e j t := by
    obtain ⟨A, hA, he⟩ := hL j
    refine ⟨A, hA, ?_⟩
    filter_upwards [hIn, he] with t ht hh x
    simpa only [G, dite_eq_left (sub_pos.mpr ht), e, γ] using hh (sub_pos.mpr ht) x
  have hvN := VolumeNormalization.volume_metric hd hV L
  have hK : 0 < (VolumeNormalization.factor V L)⁻¹ * (1 / 4 : ℝ) :=
    mul_pos (inv_pos.mpr (VolumeNormalization.factor_pos hV L)) (by norm_num)
  have hsec (x : M) (u v : TangentSpace I x) (hi : LinearIndependent ℝ ![u, v]) :
      sectionalCurvature N x u v = (VolumeNormalization.factor V L)⁻¹ * (1 / 4 : ℝ) := by
    dsimp only [N, VolumeNormalization.metric]
    rw [sectionalCurvature_scaleMetric, hplane x u v hi]
  refine ⟨N, ref, β, hβ, hvN, ?_, ?_⟩
  · intro p x u v hi
    rw [hsec x u v hi]
    have hcurv := _root_.RicciFlow.RoundCurvatureScale.curvature_of_round_volume
      hM.2.2.2 N p hK hsec
    change _ = (2 * Real.pi ^ 2 /
      (Nat.card (FundamentalGroup M p) * VolumeNormalization.volume N)) ^ (2 / 3 : ℝ) at hcurv
    rw [show VolumeNormalization.volume N = V from hvN] at hcurv
    exact hcurv
  · intro j
    obtain ⟨A, hA, h0⟩ := herrors 0
    obtain ⟨B, hB, hj⟩ := herrors j
    have he : Tendsto (e 0) (𝓝[<] T) (𝓝 0) := tendsto_duration_rpow (hγ 0) T
    have hn : ∀ᶠ t in 𝓝[<] T, 0 ≤ e 0 t :=
      hIn.mono fun t ht => (Real.rpow_pos_of_pos (sub_pos.mpr ht) _).le
    have hef : ∀ᶠ t in 𝓝[<] T, e 0 t ≤ e j t := by
      have hnear : ∀ᶠ t in 𝓝[<] T, T - 1 < t := mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (by linarith : T - 1 < T))
      filter_upwards [hIn, hnear] with t ht hlow
      have hrate : γ j ≤ γ 0 := by
        dsimp only [γ]
        exact div_le_div_of_nonneg_left hβ.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.zero_le j))
      exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht) (by linarith only [hlow]) hrate
    obtain ⟨C, hC, hnorm⟩ := VolumeNormalization.exists_normalized_error_of_metric_errors
      hd hV G L ref he hn hef hA h0 j hB hj
    refine ⟨C, hC, ?_⟩
    filter_upwards [hIn, hnorm] with t ht htx x
    simpa only [G, dite_eq_left (sub_pos.mpr ht), VolumeNormalization.metric_scaleMetric hd hV,
      N, e, γ] using htx x


-- End of hamilton_volume_normalized_round_limit_original_clock

/-- Every positive duration scale realizes the approach to T from the left. -/
theorem logObservationTime_tendsto_left (T : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (logObservationTime T b) atTop (𝓝[<] T) := by
  have hd : Tendsto (remainingDuration b) atTop (𝓝 0) := by
    change Tendsto (fun σ : ℝ => b * Real.exp (-σ)) atTop (𝓝 0)
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := b)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall (fun σ => sub_lt_self T (remainingDuration_pos hb σ))⟩
  simpa only [logObservationTime, sub_zero] using! (tendsto_const_nhds (x := T)).sub hd

include hT hD in
omit [SigmaCompactSpace M] in
private theorem observation_mem_carrier {σ : ℝ} (hσ : 0 ≤ σ) :
    logObservationTime T T σ ∈ P.D.carrier := by
  rw [hD]
  change 0 ≤ T - T * Real.exp (-σ) ∧ T - T * Real.exp (-σ) < T
  refine ⟨?_, sub_lt_self _ (mul_pos hT (Real.exp_pos _))⟩
  have hq := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hσ)) hT.le
  linarith only [hq]

include hT hD in
omit [SigmaCompactSpace M] in
private theorem observation_mem_regular {σ : ℝ} (hσ : 0 < σ) :
    logObservationTime T T σ ∈ P.D.regular := by
  rw [hD]
  change 0 < T - T * Real.exp (-σ) ∧ T - T * Real.exp (-σ) < T
  refine ⟨?_, sub_lt_self _ (mul_pos hT (Real.exp_pos _))⟩
  have hq := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hσ)) hT
  linarith only [hq]

include hM hpos hD in
/-- Starting at ordinary time zero, integrate the genuine volume
factor of the remaining-time metric. Its real inverse parametrizes every later
normalized time. The corresponding ordinary-time derivative is exactly the
reciprocal of the volume factor of the original Ricci flow. -/
theorem hamilton_exists_normalized_clock :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let b := T
    let G := P.S.remainingTimeMetric T b hT
    let V := VolumeNormalization.volume g₀
    let c := fun s => VolumeNormalization.factor V (G s)
    ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧ (∀ s ≥ 0, θ s = VolumeNormalization.clock c s) ∧
      (∀ s ≥ 0, HasDerivAt θ (c s) s) ∧
      (∀ τ ≥ 0, HasDerivAt (fun r => logObservationTime T b (θ.symm r))
        (VolumeNormalization.factor V (P.S.base.metric (logObservationTime T b (θ.symm τ))))⁻¹ τ) ∧
      ∃ J : ℝ, 0 < J ∧ ∀ τ ≥ 0, τ ≤ J * θ.symm τ := by
  classical
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  let b := T
  have hb : 0 < b := hT
  let G := P.S.remainingTimeMetric T b hb
  let V := VolumeNormalization.volume g₀
  have hV : 0 < V := VolumeNormalization.volume_pos _
  have hd : 0 < Module.finrank ℝ E := hM.2.2.2 ▸ (by decide : 0 < 3)
  let f := logObservationTime T b
  let c (s : ℝ) := VolumeNormalization.factor V (G s)
  have hc (s : ℝ) : c s = remainingDuration b s * VolumeNormalization.factor V
      (P.S.base.metric (f s)) := by
    simp only [c, G, remainingTimeMetric, VolumeNormalization.factor_scaleMetric hd hV, inv_inv, f]
  have hh : ContinuousOn c (Ici 0) := by
    intro s hs
    have hsc := VolumeNormalization.continuousOn_factor_of_metricFamilySmoothOn
      P.isSmooth.isSolution.smoothMetric hV
    have hcomp : ContinuousWithinAt (fun r => VolumeNormalization.factor V (P.S.base.metric (f r)))
        (Ici 0) s := hsc.comp
          (fun r _ => (logObservationTime_hasDerivAt T b r).continuousAt.continuousWithinAt)
          (fun r hr => observation_mem_carrier P hT hD hr) s hs
    have hDu : ContinuousAt (remainingDuration b) s := by unfold remainingDuration; fun_prop
    exact (hDu.continuousWithinAt.mul hcomp).congr (fun r _ => hc r) (hc s)
  obtain ⟨L, ref, β, hβ, _, hR⟩ :=
    hamilton_remainingTime_round_metric_original_clock P hT hM hpos hD
  have hft := logObservationTime_tendsto_left T hb
  let e (s : ℝ) := (T - f s) ^ (β / 2 ^ (0 : ℕ))
  have hγ : 0 < β / 2 ^ (0 : ℕ) := by simpa using hβ
  have he : Tendsto e atTop (𝓝 0) := (tendsto_duration_rpow hγ T).comp hft
  have hu (s : ℝ) : T - f s = remainingDuration b s := by dsimp only [f, logObservationTime]; ring
  have hn (s : ℝ) : 0 < T - f s := (hu s).symm ▸ remainingDuration_pos hb s
  obtain ⟨A, hA, h0⟩ := hR 0
  have hG0 : ∀ᶠ s in atTop, ∀ x, metricDerivNorm 0 (G s) L ref x ≤ A * e s := by
    filter_upwards [hft.eventually h0] with s hs x
    have hh := hs (hn s) x
    simpa only [G, f, e, remainingTimeMetric, hu] using hh
  obtain ⟨C, _, hfactor⟩ := VolumeNormalization.exists_factor_error_of_metric_error hd hV
    G L ref he (Eventually.of_forall fun s => (Real.rpow_pos_of_pos (hn s) _).le) hA hG0
  have ht : Tendsto c atTop (𝓝 (VolumeNormalization.factor V L)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) hfactor
      (by simpa only [mul_zero] using he.const_mul C)
  have hk := VolumeNormalization.factor_pos hV L
  obtain ⟨θ, hθ0, hθ, hθd, hθi, _, _⟩ := VolumeNormalization.exists_clock_orderIso hh
    (fun s _ => VolumeNormalization.factor_pos hV (G s)) hk ht
  have hi (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ θ.symm τ := θ.le_iff_le.mp (by simpa only
    [hθ0, θ.apply_symm_apply] using hτ)
  refine ⟨θ, hθ0, hθ, hθd, ?_, ?_⟩
  · intro τ hτ
    have hg' := (logObservationTime_hasDerivAt T b (θ.symm τ)).comp τ (hθi τ hτ)
    apply hg'.congr_deriv
    rw [hc, mul_inv_rev]
    field_simp [(remainingDuration_pos hb (θ.symm τ)).ne']
    rfl
  · obtain ⟨J, hJ, hJ'⟩ := VolumeNormalization.exists_clock_linear_upper hh hk ht
    refine ⟨J, hJ, fun τ hτ => ?_⟩
    simpa only [← hθ _ (hi τ hτ), θ.apply_symm_apply] using hJ' (θ.symm τ) (hi τ hτ)


-- End of hamilton_exists_normalized_clock

include hT hM hpos hD in
/-- Hamilton's volume-normalized positive-Ricci flow, in actual normalized time
from the initial metric. The same family starts at g₀, has constant initial
volume, and satisfies the volume-normalized Ricci evolution for each τ>0.
It converges uniformly at every derivative order to a single smooth metric on
the original manifold, with a positive exponential rate at each order. -/
theorem hamilton_volume_normalized_flow_converges_exponentially :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := VolumeNormalization.volume g₀
    let hV : 0 < V := VolumeNormalization.volume_pos _
    let c (s : ℝ) := VolumeNormalization.factor V (P.S.remainingTimeMetric T T hT s)
    ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧ (∀ s ≥ 0, θ s = VolumeNormalization.clock c s) ∧
      let t (τ : ℝ) := logObservationTime T T (θ.symm τ)
      let g (τ : ℝ) := VolumeNormalization.metric V hV (P.S.base.metric (t τ))
      g 0 = g₀ ∧
      (∀ (x : M) (u v : TangentSpace I x), ContinuousOn (fun τ => (g τ).inner x u v) (Ici 0)) ∧
      (∀ τ ≥ 0, VolumeNormalization.volume (g τ) = V) ∧
      (∀ τ > 0, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun r => (g r).inner x u v)
          (-2 * metricRicciAt (g τ) x (vec2 u v) +
            (2 / 3 : ℝ) * VolumeNormalization.averageScalar (g τ) * (g τ).inner x u v) τ) ∧
      ∃ N ref : SmoothRiemannianMetric I M, ∃ η : ℝ, 0 < η ∧
        VolumeNormalization.volume N = V ∧
        (∀ (p x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
          sectionalCurvature N x u v =
            (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ)) ∧
        ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in atTop, ∀ x,
          metricDerivNorm j (g τ) N ref x ≤ C * Real.exp (-(η / 2 ^ j) * τ) := by
  classical
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  let V := VolumeNormalization.volume g₀
  have hV : 0 < V := VolumeNormalization.volume_pos _
  have hd : 0 < Module.finrank ℝ E := hM.2.2.2 ▸ (by decide : 0 < 3)
  obtain ⟨θ, hθ0, hc, _, hit, J, hJ, hupper⟩ := hamilton_exists_normalized_clock P hT hM hpos hD
  let t (τ : ℝ) := logObservationTime T T (θ.symm τ)
  let g (τ : ℝ) := VolumeNormalization.metric V hV (P.S.base.metric (t τ))
  have hθi0 : θ.symm 0 = 0 := (congrArg θ.symm hθ0.symm).trans (θ.symm_apply_apply 0)
  have ht0 : t 0 = 0 := by simp [t, logObservationTime, remainingDuration, hθi0]
  have hstart : P.S.base.metric 0 = g₀ := by
    have hh := P.startsAt
    change P.S.base.metric P.D.initial = g₀ at hh
    simpa only [hD, RealTimeInterval.closedOpen] using hh
  have htcont : Continuous t :=
    (continuous_iff_continuousAt.mpr fun s =>
      (logObservationTime_hasDerivAt T T s).continuousAt).comp θ.symm.continuous
  have htmap : MapsTo t (Ici 0) P.D.carrier := by
    intro τ hτ
    change 0 ≤ τ at hτ
    have hs : 0 ≤ θ.symm τ := θ.le_iff_le.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
    exact observation_mem_carrier P hT hD hs
  refine ⟨θ, hθ0, hc, ?_, ?_, ?_, ?_, ?_⟩
  · change VolumeNormalization.metric V hV (P.S.base.metric (t 0)) = g₀
    rw [ht0, hstart]
    exact VolumeNormalization.metric_own_volume _
  · intro x u v
    have hf := (VolumeNormalization.continuousOn_factor_of_metricFamilySmoothOn
      P.isSmooth.isSolution.smoothMetric hV).comp htcont.continuousOn htmap
    have hcoeff := (P.isSmooth.isSolution.smoothMetric.coeff_cont x u v).comp
      htcont.continuousOn htmap
    exact hf.mul hcoeff
  · exact fun τ _ => VolumeNormalization.volume_metric hd hV (P.S.base.metric (t τ))
  · intro τ hτ x u v
    have hσ : 0 < θ.symm τ := θ.lt_iff_lt.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
    have hobs := observation_mem_regular P hT hD hσ
    have he := VolumeNormalization.normalized_metric_hasDerivAt P.S P.isSmooth.isSolution
      hV hobs (θ := t) rfl (hit τ hτ.le) x u v
    simpa only [hM.2.2.2, Nat.cast_ofNat] using he
  obtain ⟨N, ref, β, hβ, hv, hsec, herror⟩ :=
    hamilton_volume_normalized_round_limit_original_clock P hT hM hpos hD
  have htt : Tendsto t atTop (𝓝[<] T) :=
    (logObservationTime_tendsto_left T hT).comp θ.symm.tendsto_atTop
  refine ⟨N, ref, β / J, div_pos hβ hJ, hv, hsec, fun j => ?_⟩
  obtain ⟨C, hC, hj⟩ := herror j
  let γ : ℝ := β / 2 ^ j
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨C * T ^ γ, mul_nonneg hC (Real.rpow_pos_of_pos hT _).le, ?_⟩
  filter_upwards [htt.eventually hj, eventually_ge_atTop (0 : ℝ)] with τ hτ hτ0 x
  have hσ : τ / J ≤ θ.symm τ := (div_le_iff₀ hJ).mpr (by
    simpa only [mul_comm J] using hupper τ hτ0)
  have he : Real.exp (-(θ.symm τ) * γ) ≤ Real.exp (-(β / J / 2 ^ j) * τ) := by
    apply Real.exp_le_exp.mpr
    calc -(θ.symm τ) * γ ≤ -(τ / J) * γ :=
           mul_le_mul_of_nonneg_right (neg_le_neg hσ) hγ.le
         _ = _ := by dsimp only [γ]; ring
  have hpow : (T - t τ) ^ γ = T ^ γ * Real.exp (-(θ.symm τ) * γ) := by
    have htime : T - t τ = T * Real.exp (-(θ.symm τ)) := by
      dsimp only [t, logObservationTime, remainingDuration]
      ring
    rw [htime, Real.mul_rpow hT.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hb := hτ x
  change metricDerivNorm j (g τ) N ref x ≤ C * (T - t τ) ^ γ at hb
  change metricDerivNorm j (g τ) N ref x ≤ (C * T ^ γ) * Real.exp (-(β / J / 2 ^ j) * τ)
  rw [hpow, ← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hC (Real.rpow_pos_of_pos hT _).le))


-- End of hamilton_volume_normalized_flow_converges_exponentially

include hM hpos in
/-- A closed connected positive-Ricci three-manifold admits an all-forward-time
volume-normalized Ricci flow from the given metric. Every fixed spatial order
converges exponentially to one round metric of the initial volume. The set of
assumptions contains only the manifold and its initial curvature. -/
theorem exists_volume_normalized_flow_converging_to_round_metric :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := VolumeNormalization.volume g₀
    ∃ g : ℝ → SmoothRiemannianMetric I M,
      g 0 = g₀ ∧
      (∀ (x : M) (u v : TangentSpace I x), ContinuousOn (fun τ => (g τ).inner x u v) (Ici 0)) ∧
      (∀ τ ≥ 0, VolumeNormalization.volume (g τ) = V) ∧
      (∀ τ > 0, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun r => (g r).inner x u v)
          (-2 * metricRicciAt (g τ) x (vec2 u v) +
            (2 / 3 : ℝ) * VolumeNormalization.averageScalar (g τ) * (g τ).inner x u v) τ) ∧
      ∃ N ref : SmoothRiemannianMetric I M, ∃ η : ℝ, 0 < η ∧
        VolumeNormalization.volume N = V ∧
        (∀ (p x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
          sectionalCurvature N x u v =
            (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ)) ∧
        ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in atTop, ∀ x,
          metricDerivNorm j (g τ) N ref x ≤ C * Real.exp (-(η / 2 ^ j) * τ) := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  obtain ⟨T, hT, P, hD⟩ := exists_hamilton_finite_time_flow_on_closed_open hM g₀ hpos
  obtain ⟨θ, _, _, h0, hcont, hv, hpde, hlim⟩ :=
    hamilton_volume_normalized_flow_converges_exponentially P hT hM hpos hD
  exact ⟨_, h0, hcont, hv, hpde, hlim⟩

-- End of exists_volume_normalized_flow_converging_to_round_metric

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Smoothness of integrals and the volume-normalized clock -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating a jointly smooth scalar against the evolving Riemannian
measure of a closed Ricci flow gives a smooth function of every regular
time. The derivative integrates ∂ₜf − Rf, itself a jointly smooth scalar. -/
theorem contDiffOn_riemannianIntegral (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (D.regular ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, f t x ∂riemannianVolumeMeasure I M (S.base.metric t))
      D.regular := by
  let measureAt (t : ℝ) := riemannianVolumeMeasure I M (S.base.metric t)
  let evolution (F : ℝ → M → ℝ) (t : ℝ) (x : M) := deriv (fun r => F r x) t - S.scalar t x * F t x
  have hstep {F : ℝ → M → ℝ}
      (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2)
        (D.regular ×ˢ univ)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => evolution F p.1 p.2)
        (D.regular ×ˢ univ) := by
    apply ContMDiffOn.sub _ ((scalar_joint S hS).mul hF)
    intro p hp
    have hlocal := hF.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp)
    exact (timeDeriv_smoothAt hlocal (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contMDiffWithinAt
  have hd {F : ℝ → M → ℝ}
      (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2)
        (D.regular ×ˢ univ)) (t : ℝ) (ht : t ∈ D.regular) :
      HasDerivAt (fun r => ∫ x, F r x ∂measureAt r) (∫ x, evolution F t x ∂measureAt t) t :=
    hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht hF
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing f with
  | zero =>
    exact contDiffOn_zero.mpr (fun t ht => (hd hf t ht).continuousAt.continuousWithinAt)
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen D.regular_isOpen]
    refine ⟨fun t ht => (hd hf t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (hstep hf)).congr fun t ht => (hd hf t ht).deriv
-- End of contDiffOn_riemannianIntegral

/-- The actual volume and its prescribed-volume multiplier are smooth
throughout the regular time interval. -/
theorem contDiffOn_volume (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) :
    ContDiffOn ℝ ∞ (fun t => volume (S.base.metric t)) D.regular := by
  have h := contDiffOn_riemannianIntegral S hS (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  simpa only [volume, integral_const, smul_eq_mul, mul_one] using h
-- End of contDiffOn_volume

variable [Nonempty M]
/-- Smoothness of the positive volume multiplier in ordinary time. -/
theorem contDiffOn_factor (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ : ℝ} (hV : 0 < V₀) :
    ContDiffOn ℝ ∞ (fun t => factor V₀ (S.base.metric t)) D.regular := by
  have h : ContDiffOn ℝ ∞ (fun t => V₀ / volume (S.base.metric t)) D.regular :=
    contDiffOn_const.div (contDiffOn_volume S hS) (fun t _ => (volume_pos _).ne')
  exact h.rpow_const_of_ne fun t _ => (div_pos hV (volume_pos _)).ne'
-- End of contDiffOn_factor

/-- A time change satisfying t′ = b(t) is smooth wherever b is smooth.
The first derivative gives continuity, and each further derivative follows
by composing b with the preceding differentiability order of t. -/
theorem contDiffOn_of_hasDerivAt_comp {U V : Set ℝ} (hU : IsOpen U)
    {t b : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ b V)
    (hm : MapsTo t U V) (hd : ∀ s ∈ U, HasDerivAt t (b (t s)) s) :
    ContDiffOn ℝ ∞ t U := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hb.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp ih hm).congr fun s hs => (hd s hs).deriv
-- End of contDiffOn_of_hasDerivAt_comp

/-- Joint smoothness of the normalized metric on a clock whose observation
time has the reciprocal volume factor as derivative. Continuity of the actual
tensor extends to the entire carrier, including its initial time. -/
theorem metricFamilySmoothOn_normalized (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {V₀ : ℝ} (hV : 0 < V₀) {J : RealTimeInterval} {t : ℝ → ℝ}
    (ht : Continuous t) (hm : MapsTo t J.carrier D.carrier)
    (hr : MapsTo t J.regular D.regular)
    (hd : ∀ τ ∈ J.regular, HasDerivAt t (factor V₀ (S.base.metric (t τ)))⁻¹ τ) :
    MetricFamilySmoothOn J (fun τ => metric V₀ hV (S.base.metric (t τ))) := by
  let a (s : ℝ) := factor V₀ (S.base.metric s)
  have ha : ContDiffOn ℝ ∞ a D.regular := contDiffOn_factor S hS hV
  have hf := contDiffOn_of_hasDerivAt_comp J.regular_isOpen
    (ha.inv (fun s _ => (factor_pos hV (S.base.metric s)).ne')) hr hd
  have hb := ha.comp hf hr
  have hc : ContinuousOn (fun τ => a (t τ)) J.carrier :=
    (continuousOn_factor_of_metricFamilySmoothOn hS.smoothMetric hV).comp ht.continuousOn hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v w
    exact hb.mul ((hS.smoothMetric.coeff x v w).comp hf hr)
  · intro x v w
    exact hc.mul ((hS.smoothMetric.coeff_cont x v w).comp ht.continuousOn hm)
  · have htime := tensor0SFamilyContinuousOnSet.comp_time hS.smoothMetric.metricTensor_cont ht hm
    have hparam : Continuous (fun p : {τ : ℝ // τ ∈ J.carrier} × M => a (t p.1)) :=
      hc.domRestrict.comp continuous_fst
    have h := tensor0SFamilyContinuousOnSet.smul (f := fun τ _ => a (t τ)) hparam htime
    have heq (s : ℝ) (x : M) : metricTensorField (metric V₀ hV (S.base.metric s)) x =
        a s • metricTensorField (S.base.metric s) x := by
      ext v
      simp only [metric, metricTensorField_apply, scaleMetric_inner, Tensor0SSpace.smul_apply,
        smul_eq_mul, a]
    simpa only [heq] using! h
  · intro Idx _ frame U hframe i j
    have hfst : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ)
        (J.regular ×ˢ U) := contMDiff_fst.contMDiffOn
    have hfstMap : MapsTo (Prod.fst : ℝ × M → ℝ) (J.regular ×ˢ U) J.regular := fun _ h => h.1
    have htime := hf.contMDiffOn.comp hfst hfstMap
    have hscale := hb.contMDiffOn.comp hfst hfstMap
    have htmap : MapsTo (fun p : ℝ × M => (t p.1, p.2)) (J.regular ×ˢ U) (D.regular ×ˢ U) :=
      fun _ h => ⟨hr h.1, h.2⟩
    have hpair := (hS.smoothMetric.frameCompSmooth frame hframe i j).comp
      (htime.prodMk contMDiff_snd.contMDiffOn) htmap
    exact hscale.mul hpair
-- End of metricFamilySmoothOn_normalized

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Joint smoothness of Hamilton's actual volume-normalized round flow -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold
open SolutionOn
open scoped _root_.Topology _root_.Manifold ContDiff Interval

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hpos hD in
/-- The actual clock chosen from the initial volume gives a jointly smooth
family at all positive normalized times. Its metric tensor is continuous on
the entire half-line, from the original initial slice. -/
theorem hamilton_normalized_clock_metricFamilySmoothOn :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := VolumeNormalization.volume g₀
    let hV : 0 < V := VolumeNormalization.volume_pos _
    let c (s : ℝ) := VolumeNormalization.factor V (P.S.remainingTimeMetric T T hT s)
    ∀ θ : ℝ ≃o ℝ, θ 0 = 0 → (∀ s ≥ 0, θ s = VolumeNormalization.clock c s) →
      MetricFamilySmoothOn (RealTimeInterval.closedInfinite 0) (fun τ =>
        VolumeNormalization.metric V hV (P.S.base.metric (logObservationTime T T (θ.symm τ)))) := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  let V := VolumeNormalization.volume g₀
  let c (s : ℝ) := VolumeNormalization.factor V (P.S.remainingTimeMetric T T hT s)
  dsimp only
  intro θ hθ0 hθ
  obtain ⟨φ, _, hφ, _, hφd, _⟩ := hamilton_exists_normalized_clock P hT hM hpos hD
  have hσ (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ θ.symm τ :=
    θ.le_iff_le.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
  have hi (τ : ℝ) (hτ : 0 ≤ τ) : θ.symm τ = φ.symm τ := by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ _ (hσ _ hτ), ← hθ _ (hσ _ hτ), θ.apply_symm_apply]
  let t (τ : ℝ) := logObservationTime T T (θ.symm τ)
  have ht : Continuous t := (continuous_iff_continuousAt.mpr fun s =>
    (logObservationTime_hasDerivAt T T s).continuousAt).comp θ.symm.continuous
  apply VolumeNormalization.metricFamilySmoothOn_normalized P.S P.isSmooth.isSolution
    (VolumeNormalization.volume_pos g₀) (J := RealTimeInterval.closedInfinite 0) ht
  · intro τ hτ
    rw [hD]
    change 0 ≤ T - T * Real.exp (-θ.symm τ) ∧ T - T * Real.exp (-θ.symm τ) < T
    have hb := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hσ τ hτ))) hT.le
    exact ⟨by linarith only [hb], sub_lt_self _ (mul_pos hT (Real.exp_pos _))⟩
  · intro τ hτ
    rw [hD]
    change 0 < τ at hτ
    change 0 < T - T * Real.exp (-θ.symm τ) ∧ T - T * Real.exp (-θ.symm τ) < T
    have hs : 0 < θ.symm τ := θ.lt_iff_lt.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
    have hb := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)) hT
    exact ⟨by linarith only [hb], sub_lt_self _ (mul_pos hT (Real.exp_pos _))⟩
  · intro τ hτ
    change 0 < τ at hτ
    have he : t =ᶠ[𝓝 τ] fun r => logObservationTime T T (φ.symm r) := by
      filter_upwards [le_mem_nhds hτ] with r hr
      exact congrArg (logObservationTime T T) (hi r hr)
    have hd := (hφd τ hτ.le).congr_of_eventuallyEq he
    simpa only [t, hi τ hτ.le] using hd
-- End of hamilton_normalized_clock_metricFamilySmoothOn

include hM hpos in
/-- A positive-Ricci initial metric on a closed connected three-manifold
has a volume-normalized Ricci flow which is jointly smooth for positive
time and extends continuously to the initial slice as a metric tensor.
Its volume, equation, limit and exponential estimates concern this very family. -/
theorem exists_smooth_volume_normalized_flow_converging_to_round_metric :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := VolumeNormalization.volume g₀
    ∃ g : ℝ → SmoothRiemannianMetric I M,
      g 0 = g₀ ∧ MetricFamilySmoothOn (RealTimeInterval.closedInfinite 0) g ∧
      (∀ τ ≥ 0, VolumeNormalization.volume (g τ) = V) ∧
      (∀ τ > 0, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun r => (g r).inner x u v)
          (-2 * metricRicciAt (g τ) x (vec2 u v) +
            (2 / 3 : ℝ) * VolumeNormalization.averageScalar (g τ) * (g τ).inner x u v) τ) ∧
      ∃ N ref : SmoothRiemannianMetric I M, ∃ η : ℝ, 0 < η ∧
        VolumeNormalization.volume N = V ∧
        (∀ (p x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
          sectionalCurvature N x u v =
            (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ)) ∧
        ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in atTop, ∀ x,
          metricDerivNorm j (g τ) N ref x ≤ C * Real.exp (-(η / 2 ^ j) * τ) := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  obtain ⟨T, hT, P, hD⟩ := exists_hamilton_finite_time_flow_on_closed_open hM g₀ hpos
  obtain ⟨θ, hθ0, hc, h0, _, hv, hpde, hlim⟩ :=
    hamilton_volume_normalized_flow_converges_exponentially P hT hM hpos hD
  have hs := hamilton_normalized_clock_metricFamilySmoothOn P hT hM hpos hD θ hθ0 hc
  exact ⟨_, h0, hs, hv, hpde, hlim⟩
-- End of exists_smooth_volume_normalized_flow_converging_to_round_metric

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Recovering ordinary Ricci flow from its volume normalization -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set Filter MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology Interval

/-- On each compact window starting from zero, the positive integrating factor
b = exp(−∫r) gives an actual strictly increasing clock with speed b and an
inverse with derivative 1/b. Here r includes the dimension factor 2/n.
All assertions involving r or the resulting geometry are on the given window. -/
theorem exists_reverse_clock_on_window {B : ℝ} (hB : 0 < B) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 B)) :
    ∃ b : ℝ → ℝ, (∀ τ, 0 < b τ) ∧ b 0 = 1 ∧
      (∀ τ ∈ Icc 0 B, b τ = Real.exp (-(∫ v in 0..τ, r v))) ∧
      (∀ τ ∈ Icc 0 B, HasDerivAt b (-r τ * b τ) τ) ∧
      ∃ s : ℝ ≃o ℝ, s 0 = 0 ∧
        (∀ τ ∈ Icc 0 B, s τ = clock b τ) ∧
        (∀ τ ∈ Icc 0 B, HasDerivAt s (b τ) τ) ∧
        (∀ u ∈ Icc 0 (s B), HasDerivAt s.symm (b (s.symm u))⁻¹ u) := by
  let q (τ : ℝ) := r (max 0 (min B τ))
  have hq : Continuous q := hr.comp_continuous (continuous_const.max
    (continuous_const.min continuous_id)) (fun τ => ⟨le_max_left _ _,
      max_le hB.le (min_le_left B τ)⟩)
  have he (τ : ℝ) (hτ : τ ∈ Icc 0 B) : q τ = r τ := by
    simp only [q, min_eq_right hτ.2, max_eq_right hτ.1]
  let b (τ : ℝ) := Real.exp (-(clock q τ))
  have hb (τ : ℝ) : 0 < b τ := Real.exp_pos _
  have hd (τ : ℝ) : HasDerivAt b (-q τ * b τ) τ := by
    have hi : HasDerivAt (clock q) (q τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 τ)
        hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
    simpa only [b, Pi.neg_apply, mul_comm] using hi.neg.exp
  have hbcont : Continuous b := continuous_iff_continuousAt.mpr fun τ => (hd τ).continuousAt
  let β (τ : ℝ) := b (min τ B)
  have hβ : Continuous β := hbcont.comp (continuous_id.min continuous_const)
  have hl : Tendsto β atTop (𝓝 (b B)) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop B] with τ hτ
    simp only [β, min_eq_right hτ])
  obtain ⟨s, h0, hval, hspeed, hinv, _, _⟩ :=
    exists_clock_orderIso hβ.continuousOn (fun τ _ => hb _) (hb B) hl
  refine ⟨b, hb, by simp [b, clock], ?_, ?_, s, h0, ?_, ?_, ?_⟩
  · intro τ hτ
    apply congrArg (fun I : ℝ => Real.exp (-I))
    apply intervalIntegral.integral_congr
    intro w hw
    exact he w ⟨(uIcc_of_le hτ.1 ▸ hw).1, (uIcc_of_le hτ.1 ▸ hw).2.trans hτ.2⟩
  · intro τ hτ
    simpa only [he τ hτ] using hd τ
  · intro τ hτ
    rw [hval _ hτ.1]
    apply intervalIntegral.integral_congr
    intro w hw
    exact congrArg b (min_eq_left ((uIcc_of_le hτ.1 ▸ hw).2.trans hτ.2))
  · intro τ hτ
    simpa only [β, min_eq_left hτ.2] using hspeed τ hτ.1
  · intro u hu
    have hi : s.symm u ≤ B := s.le_iff_le.mp (by simpa only [s.apply_symm_apply] using hu.2)
    simpa only [β, min_eq_left hi] using hinv u hu.1
-- End of exists_reverse_clock_on_window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- Cancellation of the mean-scalar term. The derivative of the scaled
metric on the inverse clock is the ordinary Ricci equation. -/
theorem reversed_metric_hasDerivWithinAt {J U : Set ℝ}
    {g : ℝ → SmoothRiemannianMetric I M} {t u : ℝ}
    {b θ : ℝ → ℝ} (hb : ∀ t, 0 < b t) (hθt : θ u = t) (hm : MapsTo θ U J)
    (hθ : HasDerivWithinAt θ (b t)⁻¹ U u)
    (hdt : HasDerivWithinAt b (-(2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * b t) J t)
    (hflow : ∀ (x : M) (v w : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) J t)
    (x : M) (v w : TangentSpace I x) :
    let h (s : ℝ) := scaleMetric (b (θ s)) (hb _) (g (θ s))
    HasDerivWithinAt (fun s => (h s).inner x v w) (-2 * metricRicciAt (h u) x (vec2 v w)) U u := by
  dsimp only
  simp only [scaleMetric_inner, metricRicciAt_scaleMetric]
  have hd := (hdt.mul (hflow x v w))
  rw [← hθt] at hd
  apply (hd.comp u hθ hm).congr_deriv
  change
    (-(2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g (θ u)) * b (θ u) * (g (θ u)).inner x v w +
      b (θ u) * (-2 * metricRicciAt (g (θ u)) x (vec2 v w) +
        2 / (Module.finrank ℝ E : ℝ) * averageScalar (g (θ u)) * (g (θ u)).inner x v w)) *
      (b t)⁻¹ = -2 * metricRicciAt (g (θ u)) x (vec2 v w)
  rw [hθt]
  field_simp [(hb t).ne']
  ring
-- End of reversed_metric_hasDerivWithinAt

/-- Cancellation of the mean-scalar term. The derivative of the scaled
metric on the inverse clock is the ordinary Ricci equation. -/
theorem reversed_metric_hasDerivAt {g : ℝ → SmoothRiemannianMetric I M} {t u : ℝ}
    {b θ : ℝ → ℝ} (hb : ∀ t, 0 < b t) (hθt : θ u = t)
    (hθ : HasDerivAt θ (b t)⁻¹ u)
    (hdt : HasDerivAt b (-(2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * b t) t)
    (hflow : ∀ (x : M) (v w : TangentSpace I x), HasDerivAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) t)
    (x : M) (v w : TangentSpace I x) :
    let h (s : ℝ) := scaleMetric (b (θ s)) (hb _) (g (θ s))
    HasDerivAt (fun s => (h s).inner x v w) (-2 * metricRicciAt (h u) x (vec2 v w)) u := by
  have h := reversed_metric_hasDerivWithinAt (J := univ) (U := univ) hb hθt (mapsTo_univ _ _)
    hθ.hasDerivWithinAt hdt.hasDerivWithinAt (fun p a b => (hflow p a b).hasDerivWithinAt) x v w
  exact hasDerivWithinAt_univ.mp h
-- End of reversed_metric_hasDerivAt

variable [Nonempty M]

/-- Every volume-normalized solution on a compact window has an actual
ordinary-time representative. Normalizing each of its slices back to the
given volume recovers the original metric and the inverse clock speed. -/
theorem exists_reversed_flow_on_window (g : ℝ → SmoothRiemannianMetric I M)
    (hdim : 0 < Module.finrank ℝ E) {B : ℝ} (hB : 0 < B)
    (hmean : ContinuousOn (fun τ => averageScalar (g τ)) (Icc 0 B))
    (hvol : ∀ τ ∈ Icc 0 B, volume (g τ) = volume (g 0))
    (hpde : ∀ τ ∈ Ioo 0 B, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g τ) x (vec2 v w) +
          (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g τ) * (g τ).inner x v w) τ) :
    let V := volume (g 0)
    let hV : 0 < V := volume_pos _
    ∃ (b : ℝ → ℝ) (hb : ∀ τ, 0 < b τ) (s : ℝ ≃o ℝ), b 0 = 1 ∧ s 0 = 0 ∧
      (∀ τ ∈ Icc 0 B, s τ = clock b τ) ∧
      (∀ τ ∈ Icc 0 B, HasDerivAt s (b τ) τ) ∧
      let G (u : ℝ) := scaleMetric (b (s.symm u)) (hb _) (g (s.symm u))
      G 0 = g 0 ∧
      (∀ u ∈ Ioo 0 (s B), ∀ (x : M) (v w : TangentSpace I x),
        HasDerivAt (fun q => (G q).inner x v w) (-2 * metricRicciAt (G u) x (vec2 v w)) u) ∧
      (∀ u ∈ Icc 0 (s B), metric V hV (G u) = g (s.symm u)) ∧
      ∀ u ∈ Icc 0 (s B), HasDerivAt s.symm (factor V (G u)) u := by
  let V := volume (g 0)
  let r (τ : ℝ) := 2 / (Module.finrank ℝ E : ℝ) * averageScalar (g τ)
  have hr : ContinuousOn r (Icc 0 B) := continuousOn_const.mul hmean
  obtain ⟨b, hb, hb0, _, hb', s, hs0, hclock, hs, hinv⟩ := exists_reverse_clock_on_window hB hr
  have hi0 : s.symm 0 = 0 := (congrArg s.symm hs0.symm).trans (s.symm_apply_apply 0)
  have hmem (u : ℝ) (hu : u ∈ Icc 0 (s B)) : s.symm u ∈ Icc 0 B :=
    ⟨s.le_iff_le.mp (by simpa only [hs0, s.apply_symm_apply] using hu.1),
      s.le_iff_le.mp (by simpa only [s.apply_symm_apply] using hu.2)⟩
  let G (u : ℝ) := scaleMetric (b (s.symm u)) (hb _) (g (s.symm u))
  refine ⟨b, hb, s, hb0, hs0, hclock, hs, ?_, ?_, ?_, ?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [hi0, hb0, scaleMetric_inner, one_mul]
  · intro u hu x v w
    have hτ : s.symm u ∈ Ioo 0 B :=
      ⟨s.lt_iff_lt.mp (by simpa only [s.apply_symm_apply, hs0] using hu.1),
        s.lt_iff_lt.mp (by simpa only [s.apply_symm_apply] using hu.2)⟩
    apply reversed_metric_hasDerivAt (g := g) hb rfl (hinv u ⟨hu.1.le, hu.2.le⟩) _
      (hpde _ hτ) x v w
    simpa only [r, neg_mul] using hb' _ ⟨hτ.1.le, hτ.2.le⟩
  · intro u hu
    rw [metric_scaleMetric hdim (volume_pos (g 0))]
    have he := hvol _ (hmem u hu)
    simp only [← he, metric_own_volume]
  · intro u hu
    rw [factor_scaleMetric hdim (volume_pos (g 0))]
    have he := hvol _ (hmem u hu)
    simpa only [← he, factor, div_self (volume_pos _).ne', Real.one_rpow, mul_one] using hinv u hu
-- End of exists_reversed_flow_on_window

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volume preservation for any solution of the normalized equation -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The trace of −2 Ric + k g is −2 R + k n. The identity uses the true
time derivative of all the coefficients, at a single time and point. -/
theorem traceTimeDerivMetric_of_ricci_add_metric (g : ℝ → SmoothRiemannianMetric I M) {t k : ℝ}
    (x : M) (hd : ∀ (v w : TangentSpace I x), HasDerivAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) + k * (g t).inner x v w) t) :
    traceTimeDerivMetric (I := I) g t x =
      -2 * metricScalarAt (g t) x + k * (Module.finrank ℝ E : ℝ) := by
  classical
  let A := chartGramMatrix (g t) x x
  let e (i : Fin (Module.finrank ℝ E)) := chartBasisVecFiber (I := I) x i x
  let P := Matrix.of fun i j => ricciTensor (g t) x (e i) (e j)
  have hx : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hscalar := metricScalar_chartTrace_eq (g t) x
    (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))
  simp only [chartInvGramOnE_def, hx, chartInvGramMatrix] at hscalar
  have hP : (A⁻¹ * P).trace = metricScalarAt (g t) x := by
    rw [Matrix.trace_mul_comm, hscalar]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply, A, e]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hh := (chartGramMatrix_isHermitian (I := I) (g t) x x).inv
    have hij : A⁻¹ j i = A⁻¹ i j := by simpa only [star_trivial] using hh.apply i j
    rw [← hij]
    ring
  have hD : (Matrix.of fun i j => deriv (fun s => chartGramMatrix (g s) x x i j) t) =
      (-2 : ℝ) • P + k • A := by
    ext i j
    simpa only [chartGramMatrix_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, P, A, e, metricRicciAt_apply_eq_ricciTensor] using (hd (e i) (e j)).deriv
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (chartGramMatrix_det_pos (g t) x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)).ne'
  rw [traceTimeDerivMetric_eq, hD]
  change (A⁻¹ * ((-2 : ℝ) • P + k • A)).trace = _
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    A.nonsing_inv_mul hu, hP, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
-- End of traceTimeDerivMetric_of_ricci_add_metric

variable [CompactSpace M] [Nonempty M]

/-- For the volume-normalized equation the total volume derivative is
zero. Pointwise the derivative density is the mean scalar curvature minus
the scalar curvature, whose integral vanishes by the definition of mean. -/
theorem volume_hasDerivAt_zero_of_normalized {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    (hdim : 0 < Module.finrank ℝ E) {t : ℝ} (ht : t ∈ D.regular)
    (hd : ∀ (x : M) (v w : TangentSpace I x), HasDerivAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) t) :
    HasDerivAt (fun s => volume (g s)) 0 t := by
  let μ := riemannianVolumeMeasure I M (g t)
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let r := averageScalar (g t)
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have htrace (x : M) : traceTimeDerivMetric (I := I) g t x = 2 * (r - metricScalarAt (g t) x) := by
    rw [traceTimeDerivMetric_of_ricci_add_metric g x (hd x)]
    dsimp only [r]
    field_simp [hn]
    ring
  have h := first_var_joint (g_fam := g) D.regular_isOpen ht
    (fun α i j => chartGramMatrix_joint_contMDiffOn g D.regular
      (fun p hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
      α i j)
    (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  have hi : Integrable (metricScalarAt (g t)) μ :=
    (metricScalar_smooth (g t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : M) : (deriv (fun _ : ℝ => (1 : ℝ)) t +
      1 / 2 * traceTimeDerivMetric (I := I) g t x * (1 : ℝ)) = r - metricScalarAt (g t) x := by
    rw [deriv_const, htrace]
    ring
  have hz : (∫ x, r - metricScalarAt (g t) x ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) hi, integral_const, smul_eq_mul]
    change volume (g t) * ((∫ x, metricScalarAt (g t) x ∂μ) / volume (g t)) - _ = 0
    field_simp [(volume_pos (g t)).ne']
    ring
  have h' : HasDerivAt (fun s => volume (g s))
      (∫ x, deriv (fun _ : ℝ => (1 : ℝ)) t +
        1 / 2 * traceTimeDerivMetric (I := I) g t x * 1 ∂μ) t := by
    simpa only [volume, integral_const, smul_eq_mul, mul_one, riemannianMeasureFamily, μ] using h
  exact h'.congr_deriv ((integral_congr_ae (Filter.Eventually.of_forall he)).trans hz)
-- End of volume_hasDerivAt_zero_of_normalized

/-- Conservation on a closed time window needs the normalized equation only
at its interior times. Joint continuity of the metric on the carrier includes
the two endpoints in the conserved-volume conclusion. -/
theorem volume_eq_initial_of_normalized {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    (hdim : 0 < Module.finrank ℝ E) {B : ℝ}
    (hcar : Icc 0 B ⊆ D.carrier) (hreg : Ioo 0 B ⊆ D.regular)
    (hd : ∀ t ∈ Ioo 0 B, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * metricRicciAt (g t) x (vec2 v w) +
          (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) t) :
    ∀ t ∈ Icc 0 B, volume (g t) = volume (g 0) := by
  have hc : ContinuousOn (fun t => volume (g t)) D.carrier := by
    have h := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
      g hg.chartGramMatrix_continuousOn_carrier (fun _ _ => (1 : ℝ)) continuousOn_const
      isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
    simpa only [volume, integral_const, smul_eq_mul, mul_one] using h
  intro t ht
  rcases ht.1.eq_or_lt with hz | hp
  · rw [← hz]
  have hf (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun q => volume (g q)) 0 s := by
    have hsb : s ∈ Ioo 0 B := ⟨hs.1, hs.2.trans_le ht.2⟩
    exact volume_hasDerivAt_zero_of_normalized g hg hdim (hreg hsb) (hd s hsb)
  obtain ⟨x, _, he⟩ := exists_hasDerivAt_eq_slope (fun s => volume (g s)) (fun _ => 0) hp
    (hc.mono (fun q hq => hcar ⟨hq.1, hq.2.trans ht.2⟩)) hf
  rw [sub_zero] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hp.ne')
-- End of volume_eq_initial_of_normalized

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Classical uniqueness for the volume-normalized Ricci equation -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set Filter DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M]

/-- The inner product as a section over time and space, including the initial
time in a closed parameter set. -/
def JointMetricSmoothOn (J : Set ℝ) (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)

/-- A classical normalized flow on a closed time window, with the actual
right time derivative at zero in its equation and smooth coefficients up to
that initial boundary. The preserved volume is a consequence. -/
structure IsClassicalNormalizedOn (g : ℝ → SmoothRiemannianMetric I M) (B : ℝ) : Prop where
  smooth : JointMetricSmoothOn (Icc 0 B) g
  equation : ∀ t ∈ Icc 0 B, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) (Icc 0 B) t

variable {g : ℝ → SmoothRiemannianMetric I M} {B : ℝ}

/-- Computing the normalization term on a single coordinate direction
gives smoothness of the actual mean scalar up to the initial time. -/
theorem IsClassicalNormalizedOn.contDiffOn_average (h : IsClassicalNormalizedOn g B)
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E) :
    ContDiffOn ℝ ∞ (fun s => averageScalar (g s)) (Icc 0 B) := by
  classical
  let x : M := Classical.choice inferInstance
  let i : Fin (Module.finrank ℝ E) := ⟨0, hn⟩
  let v := chartBasisVecFiber (I := I) x i x
  let F (s : ℝ) := (g s).inner x v v
  let R (s : ℝ) := metricRicciAt (g s) x (vec2 v v)
  let d : ℝ := Module.finrank ℝ E
  have hd : d ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hbase := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hm : ContDiffOn ℝ ∞ F (Icc 0 B) := by
    have hG := chartGramMatrix_joint_contMDiffOn g (Icc 0 B) h.smooth x i i
    have harg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun t : ℝ => (t, x)) (Icc 0 B) :=
      contMDiffOn_id.prodMk contMDiffOn_const
    exact (hG.comp harg fun t ht => ⟨ht, hbase⟩).contDiffOn
  have hf (s : ℝ) : 0 < F s :=
    (chartGramMatrix_posDef (g s) x hbase).diag_pos
  have hgram := chartGramFamilySmoothWithinOn_of_contMDiffOn g (J := Icc 0 B) x
    (chartGramMatrix_joint_contMDiffOn g (Icc 0 B) h.smooth x)
  have hR : ContDiffOn ℝ ∞ R (Icc 0 B) := by
    have he (t : ℝ) : R t = chartRicciTensor (I := I) (g t) x i i (extChartAt I x x) := by
      change metricRicciAt (g t) x (vec2 v v) = _
      rw [metricRicciAt_apply_eq_ricciTensor]
      exact ricciTensor_chartBasisVec_alpha_eq (I := I) (g t) x i i
        (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))
    have hh : ContDiffOn ℝ ∞ (fun t => chartRicciTensor (I := I) (g t) x i i (extChartAt I x x))
        (Icc 0 B) := by
      intro s hs
      have hrc := chartRicciTensor_comp_extChartAt_contMDiffWithinAt (I := I) g x hgram i i hs
        (mem_chart_source H x)
      have harg : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun t : ℝ => (t, x))
          (Icc 0 B) s := contMDiffWithinAt_id.prodMk contMDiffWithinAt_const
      have hmap : MapsTo (fun t : ℝ => (t, x)) (Icc 0 B) (Icc 0 B ×ˢ (chartAt H x).source) :=
        fun _ ht => ⟨ht, mem_chart_source H x⟩
      exact (hrc.comp s harg hmap).contDiffWithinAt
    exact hh.congr fun t _ => he t
  have hF' := hm.derivWithin (uniqueDiffOn_Icc hB) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hq : ContDiffOn ℝ ∞ (fun s => (d / 2) * (derivWithin F (Icc 0 B) s + 2 * R s) / F s)
      (Icc 0 B) := (contDiffOn_const.mul (hF'.add (contDiffOn_const.mul hR))).div hm
    (fun s _ => (hf s).ne')
  apply hq.congr
  intro s hs
  have ht := (h.equation s hs x v v).derivWithin (uniqueDiffOn_Icc hB s hs)
  change derivWithin F (Icc 0 B) s = -2 * R s + 2 / d * averageScalar (g s) * F s at ht
  rw [ht]
  field_simp [hd, (hf s).ne']
  ring
-- End of IsClassicalNormalizedOn.contDiffOn_average

/-- The normalized equation and the classical initial condition give
constant total volume on the entire closed window. -/
theorem IsClassicalNormalizedOn.volume_eq (h : IsClassicalNormalizedOn g B)
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E) :
    ∀ t ∈ Icc 0 B, volume (g t) = volume (g 0) := by
  let D := RealTimeInterval.closed 0 B hB.le
  have hg := metricFamilySmoothOn_of_contMDiffOn D g h.smooth
  apply volume_eq_initial_of_normalized g hg hn Subset.rfl Subset.rfl
  intro t ht x v w
  exact (h.equation t ⟨ht.1.le, ht.2.le⟩ x v w).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
-- End of IsClassicalNormalizedOn.volume_eq

/-- An integrating factor solving b′ = −r b is smooth up to the endpoints
whenever the coefficient is. The equation determines each next derivative. -/
private theorem smooth_integrating_factor {b r : ℝ → ℝ} (hB : 0 < B)
    (hr : ContDiffOn ℝ ∞ r (Icc 0 B))
    (hd : ∀ τ ∈ Icc 0 B, HasDerivAt b (-r τ * b τ) τ) :
    ContDiffOn ℝ ∞ b (Icc 0 B) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hB)]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (((hr.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).neg).mul ih).congr fun s hs =>
      (hd s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hB s hs)

/-- The reciprocal-speed ODE likewise bootstraps all derivatives of the
inverse clock within its true ordinary-time interval. -/
private theorem smooth_inverse_time {C : ℝ} (hC : 0 < C) {t b : ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b (Icc 0 B)) (hp : ∀ s, 0 < b s)
    (hm : MapsTo t (Icc 0 C) (Icc 0 B))
    (hd : ∀ s ∈ Icc 0 C, HasDerivAt t (b (t s))⁻¹ s) :
    ContDiffOn ℝ ∞ t (Icc 0 C) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hC)]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (((hb.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp ih hm).inv (fun u _ => (hp _).ne')).congr
      fun s hs => (hd s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hC s hs)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M] in
private theorem smooth_scaled_metric {U J : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : JointMetricSmoothOn J g) {t c : ℝ → ℝ} (hp : ∀ s, 0 < c s)
    (hc : ContDiffOn ℝ ∞ c U) (ht : ContDiffOn ℝ ∞ t U) (hm : MapsTo t U J) :
    JointMetricSmoothOn U (fun u => scaleMetric (c u) (hp u) (g (t u))) := by
  unfold JointMetricSmoothOn
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun u => scaleMetric (c u) (hp u) (g (t u))) U
  intro x i j
  let W := (trivializationAt E (TangentSpace I) x).baseSet
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) (U ×ˢ W) :=
    contMDiff_fst.contMDiffOn
  have hfmap : MapsTo (Prod.fst : ℝ × M → ℝ) (U ×ˢ W) U := fun _ h => h.1
  have hscale := hc.contMDiffOn.comp hf hfmap
  have htime := ht.contMDiffOn.comp hf hfmap
  have hmap : MapsTo (fun p : ℝ × M => (t p.1, p.2)) (U ×ˢ W) (J ×ˢ W) :=
    fun _ h => ⟨hm h.1, h.2⟩
  have hGram := (chartGramMatrix_joint_contMDiffOn g J hg x i j).comp
    (htime.prodMk contMDiff_snd.contMDiffOn) hmap
  simpa only [chartGramMatrix_apply, scaleMetric_inner] using! hscale.mul hGram

/-- The reversed classical metric has the full up-to-initial smoothness
and the right-hand ordinary Ricci equation needed for forward uniqueness. -/
theorem IsClassicalNormalizedOn.exists_ordinary_representative (h : IsClassicalNormalizedOn g B)
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E) :
    let V := volume (g 0)
    let hV : 0 < V := volume_pos _
    ∃ (s : ℝ ≃o ℝ) (G : ℝ → SmoothRiemannianMetric I M), s 0 = 0 ∧ G 0 = g 0 ∧
      JointMetricSmoothOn (Icc 0 (s B)) G ∧
      (∀ u ∈ Ico 0 (s B), ∀ (x : M) (v w : TangentSpace I x),
        HasDerivWithinAt (fun q => (G q).inner x v w)
          (-2 * metricRicciAt (G u) x (vec2 v w)) (Ici 0) u) ∧
      (∀ u ∈ Icc 0 (s B), metric V hV (G u) = g (s.symm u)) ∧
      ∀ u ∈ Icc 0 (s B), HasDerivAt s.symm (factor V (G u)) u := by
  let V := volume (g 0)
  let r (τ : ℝ) := 2 / (Module.finrank ℝ E : ℝ) * averageScalar (g τ)
  have hr : ContDiffOn ℝ ∞ r (Icc 0 B) := contDiffOn_const.mul (h.contDiffOn_average hB hn)
  obtain ⟨b, hb, hb0, _, hb', s, hs0, _, _, hinv⟩ :=
    exists_reverse_clock_on_window hB hr.continuousOn
  have hi0 : s.symm 0 = 0 := (congrArg s.symm hs0.symm).trans (s.symm_apply_apply 0)
  have hC : 0 < s B := hs0 ▸ s.strictMono hB
  have hm : MapsTo s.symm (Icc 0 (s B)) (Icc 0 B) := fun u hu =>
    ⟨s.le_iff_le.mp (by simpa only [hs0, s.apply_symm_apply] using hu.1),
      s.le_iff_le.mp (by simpa only [s.apply_symm_apply] using hu.2)⟩
  have hbs := smooth_integrating_factor hB hr hb'
  have ht := smooth_inverse_time hC hbs hb hm hinv
  let G (u : ℝ) := scaleMetric (b (s.symm u)) (hb _) (g (s.symm u))
  refine ⟨s, G, hs0, ?_, smooth_scaled_metric g h.smooth (fun u => hb (s.symm u))
    (hbs.comp ht hm) ht hm, ?_, ?_, ?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [G, hi0, hb0, scaleMetric_inner, one_mul]
  · intro u hu x v w
    have hc : u ∈ Icc 0 (s B) := ⟨hu.1, hu.2.le⟩
    have he : HasDerivWithinAt (fun q => (G q).inner x v w) (-2 * metricRicciAt (G u) x (vec2 v w))
        (Icc 0 (s B)) u := by
      apply reversed_metric_hasDerivWithinAt (g := g) hb rfl hm (hinv _ hc).hasDerivWithinAt _
        (h.equation _ (hm hc)) x v w
      simpa only [r, neg_mul] using (hb' _ (hm hc)).hasDerivWithinAt (s := Icc 0 B)
    apply he.mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hu.2))
  · intro u hu
    change metric V _ (scaleMetric _ _ _) = _
    rw [metric_scaleMetric hn (volume_pos (g 0))]
    have hv := h.volume_eq hB hn _ (hm hu)
    simp only [← hv, metric_own_volume]
  · intro u hu
    change HasDerivAt _ (factor V (scaleMetric _ _ _)) u
    rw [factor_scaleMetric hn (volume_pos (g 0))]
    have hv := h.volume_eq hB hn _ (hm hu)
    simpa only [V, ← hv, factor, div_self (volume_pos _).ne', Real.one_rpow, mul_one] using
      hinv u hu
-- End of IsClassicalNormalizedOn.exists_ordinary_representative

/-- On the overlap of two ordinary-time windows, equality of the recovered
metrics gives equality of their inverse clocks: their derivatives are the
same volume multiplier and both start at zero. The shorter ordinary window
therefore ends at the same normalized time as the longer one. -/
private theorem clocks_agree_on_common_window (s₁ s₂ : ℝ ≃o ℝ) (hB : 0 < B)
    (h₁ : s₁ 0 = 0) (h₂ : s₂ 0 = 0)
    (hd : ∀ u ∈ Ioo 0 (min (s₁ B) (s₂ B)),
      HasDerivAt (fun u => s₁.symm u - s₂.symm u) 0 u) :
    s₁ B = s₂ B ∧ EqOn (⇑s₁.symm) (⇑s₂.symm) (Icc 0 (s₁ B)) := by
  let U := min (s₁ B) (s₂ B)
  have hp : 0 < U := lt_min (h₁ ▸ s₁.strictMono hB) (h₂ ▸ s₂.strictMono hB)
  have h10 : s₁.symm 0 = 0 := (congrArg s₁.symm h₁.symm).trans (s₁.symm_apply_apply 0)
  have h20 : s₂.symm 0 = 0 := (congrArg s₂.symm h₂.symm).trans (s₂.symm_apply_apply 0)
  have hi : EqOn (⇑s₁.symm) (⇑s₂.symm) (Icc 0 U) := by
    intro u hu
    rcases hu.1.eq_or_lt with hz | hpos
    · rw [← hz, h10, h20]
    obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope (fun x => s₁.symm x - s₂.symm x)
      (fun _ => 0) hpos (s₁.symm.continuous.sub s₂.symm.continuous).continuousOn
      (fun x hx => hd x ⟨hx.1, hx.2.trans_le hu.2⟩)
    simp only [h10, h20, sub_zero, sub_self] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hpos.ne')
  have he := hi (right_mem_Icc.mpr hp.le)
  have hB' : s₁ B = s₂ B := by
    rcases le_total (s₁ B) (s₂ B) with h | h
    · simp only [U, min_eq_left h, s₁.symm_apply_apply] at he
      simpa only [s₂.apply_symm_apply] using (congrArg s₂ he).symm
    · simp only [U, min_eq_right h, s₂.symm_apply_apply] at he
      simpa only [s₁.apply_symm_apply] using (congrArg s₁ he).symm
  exact ⟨hB', by simpa only [U, ← hB', min_self] using hi⟩
-- End of clocks_agree_on_common_window

/-- Any two classical volume-normalized Ricci flows on the same closed
manifold from the same initial metric agree on the whole window. Only the
actual normalized equations, smoothness up to the starting slice, and the
ordinary forward uniqueness theorem are used; no prescribed equality of
volumes, clocks, or reverse flows is assumed. -/
theorem normalized_flow_forward_unique {g₁ g₂ : ℝ → SmoothRiemannianMetric I M}
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E)
    (h₁ : IsClassicalNormalizedOn g₁ B) (h₂ : IsClassicalNormalizedOn g₂ B)
    (hinit : g₁ 0 = g₂ 0) : EqOn g₁ g₂ (Icc 0 B) := by
  obtain ⟨s₁, G₁, hs₁, hG₁, hsm₁, hpde₁, hm₁, hd₁⟩ :=
    h₁.exists_ordinary_representative hB hn
  obtain ⟨s₂, G₂, hs₂, hG₂, hsm₂, hpde₂, hm₂, hd₂⟩ :=
    h₂.exists_ordinary_representative hB hn
  let U := min (s₁ B) (s₂ B)
  have hU : 0 < U := lt_min (hs₁ ▸ s₁.strictMono hB) (hs₂ ▸ s₂.strictMono hB)
  have sub₁ : Icc 0 U ⊆ Icc 0 (s₁ B) := Icc_subset_Icc_right (min_le_left _ _)
  have sub₂ : Icc 0 U ⊆ Icc 0 (s₂ B) := Icc_subset_Icc_right (min_le_right _ _)
  have his₁ : Ico 0 U ⊆ Ico 0 (s₁ B) := Ico_subset_Ico_right (min_le_left _ _)
  have his₂ : Ico 0 U ⊆ Ico 0 (s₂ B) := Ico_subset_Ico_right (min_le_right _ _)
  have hg : EqOn G₁ G₂ (Ico 0 U) := by
    apply ricci_flow_forward_unique_of_joint_contMDiffOn G₁ G₂ hU
    · exact hsm₁.mono (Set.prod_mono (Ico_subset_Icc_self.trans sub₁) Subset.rfl)
    · exact hsm₂.mono (Set.prod_mono (Ico_subset_Icc_self.trans sub₂) Subset.rfl)
    · intro u hu x v w
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hpde₁ u (his₁ hu) x v w
    · intro u hu x v w
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hpde₂ u (his₂ hu) x v w
    · exact hG₁.trans (hinit.trans hG₂.symm)
  have hclosed (u : ℝ) (hu : u ∈ Icc 0 U) : G₁ u = G₂ u := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    let D := RealTimeInterval.closed 0 U hU.le
    have h₁' := metricFamilySmoothOn_of_contMDiffOn D G₁ (hsm₁.mono (Set.prod_mono sub₁ Subset.rfl))
    have h₂' := metricFamilySmoothOn_of_contMDiffOn D G₂ (hsm₂.mono (Set.prod_mono sub₂ Subset.rfl))
    have he : EqOn (fun r => (G₁ r).inner x v w) (fun r => (G₂ r).inner x v w) (Ico 0 U) :=
      fun r hr => congrArg (fun a : SmoothRiemannianMetric I M => a.inner x v w) (hg hr)
    exact he.of_subset_closure (h₁'.coeff_cont x v w) (h₂'.coeff_cont x v w) Ico_subset_Icc_self
      (by change Icc 0 U ⊆ closure (Ico 0 U); rw [closure_Ico hU.ne]) hu
  have hvol : volume (g₁ 0) = volume (g₂ 0) := congrArg volume hinit
  obtain ⟨hend, hi⟩ := clocks_agree_on_common_window s₁ s₂ hB hs₁ hs₂ (by
    intro u hu
    have hm : u ∈ Icc 0 U := ⟨hu.1.le, hu.2.le⟩
    have hh := (hd₁ u (sub₁ hm)).sub (hd₂ u (sub₂ hm))
    simpa only [hclosed u hm, hvol, sub_self, Pi.sub_def] using! hh)
  intro τ hτ
  let u := s₁ τ
  have hu : u ∈ Icc 0 (s₁ B) := ⟨hs₁ ▸ s₁.monotone hτ.1, s₁.monotone hτ.2⟩
  have hu' : u ∈ Icc 0 U := by simpa only [U, ← hend, min_self] using hu
  have hτ₁ : s₁.symm u = τ := s₁.symm_apply_apply τ
  have hτ₂ : s₂.symm u = τ := (hi hu).symm.trans hτ₁
  calc g₁ τ = metric (volume (g₁ 0)) (volume_pos _) (G₁ u) := hτ₁ ▸ (hm₁ u hu).symm
       _ = metric (volume (g₂ 0)) (volume_pos _) (G₂ u) := by
         apply SmoothRiemannianMetric.ext_inner
         intro x v w
         simp only [metric, scaleMetric_inner, hvol, hclosed u hu']
       _ = g₂ τ := hτ₂ ▸ hm₂ u (sub₂ hu')
-- End of normalized_flow_forward_unique

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Hamilton's finite-time flow with its classical initial regularity

The lifespan selection below retains the regularity fields in the maximal
witness of DifferentialGeometry's `Extension.Maximal.Flow` and
`DimensionThree.PositiveRicci.Extinction` (Apache License 2.0).
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold VolumeNormalization
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The positive-Ricci Hamilton witness retains both smoothness and its
ordinary Ricci equation at the initial boundary. Its curvature is unbounded
at its finite maximal endpoint, as required for the rescaling proof. -/
theorem exists_classical_hamilton_finite_time_flow
    (hM : isClosedThreeManifold (I := I) (M := M)) (g₀ : SmoothRiemannianMetric I M)
    (hpos : positiveRicciMetric g₀) :
    ∃ T : ℝ, ∃ hT : 0 < T, ∃ P : HamiltonFiniteTimeFlow (I := I) g₀,
      P.D = RealTimeInterval.closedOpen 0 T hT ∧
      JointMetricSmoothOn (Ico 0 T) P.S.base.metric ∧
      ∀ t ∈ Ico 0 T, ∀ (x : M) (v w : TangentSpace I x),
        HasDerivWithinAt (fun r => (P.S.base.metric r).inner x v w)
          (-2 * metricRicciAt (P.S.base.metric t) x (vec2 v w)) (Ici 0) t := by
  classical
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  have hn : Module.finrank ℝ E = 3 := hM.2.2.2
  let : NeZero (Module.finrank ℝ E) := ⟨hn ▸ (by decide : 3 ≠ 0)⟩
  have hR := scalar_pos_of_ricci g₀ hn hpos
  obtain ⟨c, hc⟩ := exists_initialScalarMinimum_of_continuous
    (M := M) (fun _ x => metricScalarAt g₀ x) (metricScalar_smooth g₀).continuous
  have hb : BddAbove {t : ℝ | Nonempty (FlowTo g₀ t)} := by
    refine ⟨3 / (2 * c), ?_⟩
    rintro t ⟨P⟩
    exact flow_end_le g₀ hn hR P.time_pos hc P.S P.isSolution P.start
  obtain ⟨T, F, hmax⟩ := exists_maximal_flowTo_of_bddAbove g₀ hb
  have hu := rmUnbounded_of_maximal hn F.isSolution hmax (rm04Realizes_metric F.S)
  let P : HamiltonFiniteTimeFlow (I := I) g₀ :=
    { D := RealTimeInterval.closedOpen 0 T F.time_pos
      S := F.S
      isSmooth := smoothOfSolution F.S F.isSolution
      startsAt := F.start
      curvUnbounded := fun k => by
        obtain ⟨t, x, ht, hT, hk⟩ := hu k
        exact ⟨t, x, ⟨ht, hT⟩, by simpa only [curvatureNormSq] using hk⟩ }
  refine ⟨T, F.time_pos, P, rfl, ?_, ?_⟩
  · exact metricCLMSection_jointContMDiffOn_of_chartGram_on F.S.family.metric _ F.joint
  · intro t ht x v w
    simpa only [P, metricRicciAt_apply_eq_ricciTensor] using! F.pde t ht x v w
-- End of exists_classical_hamilton_finite_time_flow

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Tensor interpolation from bounds on a geodesic ball -/

open Bundle Filter Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section
namespace RicciFlow.TensorInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem complete_geodesic_for_ball (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (x : M) (v : TangentSpace I x) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧ IsGeodesic g γ ∧ γ 0 = x ∧
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun p w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g p w
  obtain ⟨γ, hgeo, hstart, hv, hcont⟩ :=
    Exponential.exists_complete_geodesic_at_velocity g hnorm x v
  exact ⟨γ, (Exponential.isGeodesic_contMDiff g hgeo hcont).of_le (by decide), hgeo, hstart, hv⟩

/-- Only the tensor and Hessian bounds on the closed radius-r ball around
the evaluation point are needed in the geodesic interpolation estimate. -/
theorem gradient_norm_le_on_ball {s : ℕ} (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g)
    (T : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) {r A B : ℝ} (hr : 0 < r)
    (hT : ∀ y, riemannianEDistOf g x y ≤ ENNReal.ofReal r → √(normSq0S g y s (T y)) ≤ A)
    (hH : ∀ y, riemannianEDistOf g x y ≤ ENNReal.ofReal r →
      √(normSq0S g y (s + 2) (iterCov g s T 2 y)) ≤ B) :
    √(normSq0S g x (s + 1) (covStep g s T x)) ≤
      √(Module.finrank ℝ E : ℝ) * (2 * A / r + B * r / 2) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let d := 2 * A / r + B * r / 2
  have hd : 0 ≤ d := by
    have hA := (Real.sqrt_nonneg _).trans (hT x (by simp [riemannianEDistOf_self]))
    have hB := (Real.sqrt_nonneg _).trans (hH x (by simp [riemannianEDistOf_self]))
    dsimp only [d]
    positivity
  have hdir (i) : √(normSq0S g x s (tensor0SCurry s x (covStep g s T x) (b i))) ≤ d := by
    obtain ⟨γ, hγ, hgeo, hstart, hv⟩ := complete_geodesic_for_ball g hg x (b i)
    subst x
    have hcont : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := hγ.of_le (by decide)
    have hu (t : ℝ) :
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1 := by
      rw [HopfRinow.geodesic_speed_constant g hgeo hcont t 0, hv]
      simpa using hb i i
    have hball (t : ℝ) (ht : t ∈ Icc 0 r) :
        riemannianEDistOf g (γ 0) (γ t) ≤ ENNReal.ofReal r := by
      apply (riemannianEDistOf_le_arcLength g ht.1 hcont.contMDiffOn).trans
      have hlen : Variation.arcLength g γ 0 t = t := by
        unfold Variation.arcLength
        calc
          _ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
            apply intervalIntegral.integral_congr
            exact fun u _ => (congrArg Real.sqrt (hu u)).trans Real.sqrt_one
          _ = t := by simp
      rw [hlen]
      exact ENNReal.ofReal_le_ofReal ht.2
    exact directional_norm_le_along_geodesic g T γ hγ hgeo b hb i hv hr
      (hT _ (hball 0 ⟨le_rfl, hr.le⟩)) (hT _ (hball r ⟨hr.le, le_rfl⟩))
      (fun t ht => hH _ (hball t ht))
  have hs : normSq0S g x (s + 1) (covStep g s T x) ≤ (Module.finrank ℝ E : ℝ) * d ^ 2 := by
    rw [← normSq0S_curry_sum g x s b (metricInverseInBasis_of_orthonormal g b hb)]
    calc
      _ ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), d ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsq := sq_le_sq' ((neg_nonpos.mpr hd).trans (Real.sqrt_nonneg _)) (hdir i)
        simpa only [Real.sq_sqrt (normSq0S_nonneg ..)] using hsq
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hd] using Real.sqrt_le_sqrt hs
-- End of gradient_norm_le_on_ball

end RicciFlow.TensorInterpolation

end

end

section

/-! # Supremum interpolation between two covariant derivative orders -/

open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

namespace RicciFlow.TensorInterpolation

/-- Weights that turn each adjacent-order Taylor estimate into a bound by
the two neighboring weighted norms. -/
private def weight (h L : ℝ) (i : ℕ) := h ^ i * L ^ (i ^ 2)

private theorem weight_succ (h L : ℝ) (i : ℕ) :
    weight h L (i + 1) = weight h L i * (h * L ^ (2 * i + 1)) := by
  rw [weight, weight, show (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) by ring, pow_add, pow_succ h]
  ring

private theorem weighted_three_terms {c h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (a : ℕ → ℝ) (i : ℕ)
    (hbound : ∀ r > 0, a (i + 1) ≤ c * (2 * a i / r + r * a (i + 2) / 2)) :
    L * (a (i + 1) * weight h L (i + 1)) ≤
      c * (a i * weight h L i + a (i + 2) * weight h L (i + 2)) := by
  let d := h * L ^ (2 * i + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hnext : weight h L (i + 1) = weight h L i * d := weight_succ h L i
  have hlast : weight h L (i + 2) = weight h L (i + 1) * (d * L ^ 2) := by
    rw [weight_succ h L (i + 1), show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
    dsimp only [d]
    ring
  have hw : 0 ≤ weight h L (i + 1) := by dsimp [weight]; positivity
  have htrial := hbound (2 * L * d) (by positivity)
  calc
    L * (a (i + 1) * weight h L (i + 1)) ≤
        L * ((c * (2 * a i / (2 * L * d) + (2 * L * d) * a (i + 2) / 2)) *
          weight h L (i + 1)) := by gcongr
    _ = _ := by rw [hlast, hnext]; field_simp
-- End of weighted_three_terms

/-- With a strict barrier coefficient any positive maximum has to occur at
one of the two endpoints of the finite list. -/
private theorem max_le_of_neighbors {c L : ℝ} (hc : 0 ≤ c) (hL : 2 * c < L)
    {m : ℕ} (b : ℕ → ℝ) (hb0 : 0 ≤ b 0)
    (h : ∀ i, i + 2 ≤ m → L * b (i + 1) ≤ c * (b i + b (i + 2))) (j : ℕ) (hj : j ≤ m) :
    b j ≤ max (b 0) (b m) := by
  obtain ⟨i, hi, hmax⟩ := (Finset.range (m + 1)).exists_max_image b ⟨0, by simp⟩
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hji := hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  by_cases he0 : i = 0
  · exact hji.trans (he0 ▸ le_max_left _ _)
  by_cases hem : i = m
  · exact hji.trans (hem ▸ le_max_right _ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0
  by_contra! hf
  have hp : 0 < b (k + 1) := ((hb0.trans (le_max_left _ _)).trans_lt hf).trans_le hji
  have hk : k + 2 ≤ m := by omega
  have hl := hmax k (Finset.mem_range.mpr (by omega))
  have hr := hmax (k + 2) (Finset.mem_range.mpr (by omega))
  have h' := (h k hk).trans (mul_le_mul_of_nonneg_left (add_le_add hl hr) hc)
  nlinarith only [h', mul_pos (sub_pos.mpr hL) hp]
-- End of max_le_of_neighbors

private theorem weight_at_rescaled_length {h L : ℝ} (hL : 0 < L) (j m : ℕ) (hj : j ≤ m) :
    weight (h / L ^ m) L j = h ^ j / L ^ (j * (m - j)) := by
  have he : m * j = j ^ 2 + j * (m - j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    ring
  dsimp only [weight]
  rw [div_pow, ← pow_mul, he, pow_add]
  field_simp

/-- The scale-parametrized interpolation inequality for any nonnegative finite
string satisfying the adjacent Taylor inequalities. -/
private theorem norm_mul_length_pow_le {c L : ℝ} (hc : 0 ≤ c) (hL : 2 * c < L)
    (m : ℕ) (a : ℕ → ℝ)
    (ha0 : 0 ≤ a 0)
    (hstep : ∀ i, i + 2 ≤ m → ∀ r > 0, a (i + 1) ≤ c * (2 * a i / r + r * a (i + 2) / 2))
    (j : ℕ) (hj : j ≤ m) (h : ℝ) (hh : 0 < h) :
    a j * h ^ j ≤ L ^ (j * (m - j)) * max (a 0) (a m * h ^ m) := by
  have hp : 0 < L := (by positivity : 0 ≤ 2 * c).trans_lt hL
  let u := h / L ^ m
  have hu : 0 < u := div_pos hh (pow_pos hp _)
  let b := fun i => a i * weight u L i
  have h0 : b 0 = a 0 := by simp [b, weight]
  have hlast : b m = a m * h ^ m := by simp [b, u, weight_at_rescaled_length hp m m le_rfl]
  have hrec (i : ℕ) (hi : i + 2 ≤ m) : L * b (i + 1) ≤ c * (b i + b (i + 2)) :=
    weighted_three_terms hu hp a i (hstep i hi)
  have hmax := max_le_of_neighbors hc hL b (h0 ▸ ha0) hrec j hj
  rw [h0, hlast] at hmax
  change a j * weight (h / L ^ m) L j ≤ _ at hmax
  rw [weight_at_rescaled_length hp j m hj, ← mul_div_assoc] at hmax
  simpa only [mul_comm (max _ _) _] using (div_le_iff₀ (pow_pos hp _)).mp hmax
-- End of norm_mul_length_pow_le

private theorem optimize_positive_endpoints {L A B : ℝ} (hL : 0 < L)
    (hA : 0 < A) (hB : 0 < B) {m j : ℕ} (hm : 0 < m) {X : ℝ}
    (h : ∀ r > 0, X * r ^ j ≤ L ^ (j * (m - j)) * max A (B * r ^ m)) :
    X ≤ L ^ (j * (m - j)) * A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let r := (A / B) ^ ((m : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hA hB) _
  have hrm : r ^ m = A / B := Real.rpow_inv_natCast_pow (div_pos hA hB).le hm.ne'
  have hrj : r ^ j = A ^ ((j : ℝ) / m) / B ^ ((j : ℝ) / m) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hA hB).le,
      show (m : ℝ)⁻¹ * (j : ℝ) = (j : ℝ) / m by ring,
      Real.div_rpow hA.le hB.le]
  have hh := h r hr
  rw [hrm, show B * (A / B) = A by field_simp, max_self] at hh
  apply ((le_div_iff₀ (pow_pos hr j)).mpr hh).trans_eq
  rw [hrj, Real.rpow_sub hA, Real.rpow_one]
  field_simp

private theorem optimize_endpoints {L A B : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) {X : ℝ}
    (h : ∀ r > 0, X * r ^ j ≤ L ^ (j * (m - j)) * max A (B * r ^ m)) :
    X ≤ L ^ (j * (m - j)) * A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let q := (j : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr ((div_le_one hm').mpr (by exact_mod_cast hj))
  let F := fun ε : ℝ => L ^ (j * (m - j)) * (A + ε) ^ (1 - q) * (B + ε) ^ q
  have hc : Continuous F := (continuous_const.mul
    ((Real.continuous_rpow_const hq1).comp (continuous_const.add continuous_id))).mul
      ((Real.continuous_rpow_const hq0).comp (continuous_const.add continuous_id))
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hc.continuousAt.continuousWithinAt
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), X ≤ F ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    refine optimize_positive_endpoints hL (by linarith : 0 < A + ε) (by linarith : 0 < B + ε) hm ?_
    intro r hr
    apply (h r hr).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL.le _)
    exact max_le_max (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr.le _))
  simpa only [F, q, add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds ht hnear
-- End of optimize_endpoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Supremum of the Hilbert–Schmidt norm of the specified covariant derivative.
The estimates below supply boundedness of the range in this definition. -/
def covariantDerivativeSupNorm (g : SmoothRiemannianMetric I M) {s : ℕ}
    (W : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) (j : ℕ) : ℝ :=
  ⨆ x : M, √(normSq0S g x (s + j) (iterCov g s W j x))

variable [I.Boundaryless] [Nonempty M] [NeZero (Module.finrank ℝ E)]
  [CompleteSpace E] [SigmaCompactSpace M]

/-- Supremum interpolation between the zeroth and the m-th covariant derivative
on a complete manifold. On a noncompact slice the derivatives through order m
are assumed bounded. The constant depends only on dimension and derivative orders. -/
theorem covariantDerivativeSupNorm_interpolation (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m)
    (hbounded : ∀ k ≤ m, ∃ D : ℝ, ∀ x : M,
      √(normSq0S g x (s + k) (iterCov g s W k x)) ≤ D) (j : ℕ) (hj : j ≤ m) :
    covariantDerivativeSupNorm g W j ≤
      (2 * √(Module.finrank ℝ E : ℝ)) ^ (j * (m - j)) *
        (covariantDerivativeSupNorm g W 0) ^ (1 - (j : ℝ) / m) *
        (covariantDerivativeSupNorm g W m) ^ ((j : ℝ) / m) := by
  let a := covariantDerivativeSupNorm g W
  let c := √(Module.finrank ℝ E : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hb (k : ℕ) (hk : k ≤ m) : BddAbove (range
      (fun x : M => √(normSq0S g x (s + k) (iterCov g s W k x)))) := by
    obtain ⟨D, hD⟩ := hbounded k hk
    exact ⟨D, by rintro _ ⟨y, rfl⟩; exact hD y⟩
  have hpt (k : ℕ) (hk : k ≤ m) (x : M) :
      √(normSq0S g x (s + k) (iterCov g s W k x)) ≤ a k := le_ciSup (hb k hk) x
  have ha (k : ℕ) (hk : k ≤ m) : 0 ≤ a k :=
    (Real.sqrt_nonneg _).trans (hpt k hk (Classical.arbitrary M))
  have hstep (i : ℕ) (hi : i + 2 ≤ m) (r : ℝ) (hr : 0 < r) :
      a (i + 1) ≤ c * (2 * a i / r + r * a (i + 2) / 2) := by
    apply ciSup_le
    intro x
    have h := gradient_norm_le_of_complete g hg (iterCov g s W i)
      (hpt i (by omega)) (hpt (i + 2) hi) x hr
    simpa only [mul_comm (a (i + 2)) r] using! h
  let F := fun L : ℝ => L ^ (j * (m - j)) * (a 0) ^ (1 - (j : ℝ) / m) * (a m) ^ ((j : ℝ) / m)
  have hf : Continuous F := ((continuous_id.pow _).mul continuous_const).mul continuous_const
  have ht : Tendsto F (𝓝[>] (2 * c)) (𝓝 (F (2 * c))) := hf.continuousAt.continuousWithinAt
  have hl : ∀ᶠ L in 𝓝[>] (2 * c), a j ≤ F L := by
    filter_upwards [self_mem_nhdsWithin] with L hL
    change 2 * c < L at hL
    exact optimize_endpoints ((by positivity : 0 ≤ 2 * c).trans_lt hL) (ha 0 (Nat.zero_le _))
      (ha m le_rfl) hm hj (norm_mul_length_pow_le hc hL m a (ha 0 (Nat.zero_le _)) hstep j hj)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht hl
-- End of covariantDerivativeSupNorm_interpolation

private theorem norm_iterCov_le_of_bounded (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m)
    (hbounded : ∀ k ≤ m, ∃ D : ℝ, ∀ x : M,
      √(normSq0S g x (s + k) (iterCov g s W k x)) ≤ D) {A B : ℝ}
    (hA : ∀ x, √(normSq0S g x s (W x)) ≤ A)
    (hB : ∀ x, √(normSq0S g x (s + m) (iterCov g s W m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) (x : M) :
    √(normSq0S g x (s + j) (iterCov g s W j x)) ≤
      (2 * √(Module.finrank ℝ E : ℝ)) ^ (j * (m - j)) *
        A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  have hb (k : ℕ) (hk : k ≤ m) : BddAbove (range
      (fun y : M => √(normSq0S g y (s + k) (iterCov g s W k y)))) := by
    obtain ⟨D, hD⟩ := hbounded k hk
    exact ⟨D, by rintro _ ⟨y, rfl⟩; exact hD y⟩
  have hi := covariantDerivativeSupNorm_interpolation g hg W hm hbounded j hj
  have h0 : covariantDerivativeSupNorm g W 0 ≤ A := ciSup_le hA
  have hmB : covariantDerivativeSupNorm g W m ≤ B := ciSup_le hB
  have hn (k : ℕ) (hk : k ≤ m) : 0 ≤ covariantDerivativeSupNorm g W k :=
    (Real.sqrt_nonneg _).trans (le_ciSup (hb k hk) x)
  have hz : 0 ≤ (j : ℝ) / m := by positivity
  have h1 : 0 ≤ 1 - (j : ℝ) / m := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hj))
  apply ((le_ciSup (hb j hj) x).trans hi).trans
  have hleft := Real.rpow_le_rpow (hn 0 (Nat.zero_le _)) h0 h1
  have hright := Real.rpow_le_rpow (hn m le_rfl) hmB hz
  exact mul_le_mul (mul_le_mul_of_nonneg_left hleft (by positivity)) hright
    (Real.rpow_nonneg (hn m le_rfl) _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg ((hn 0 (Nat.zero_le _)).trans h0) _))

section CompleteSlices

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [T2Space N] [J.Boundaryless] [PreconnectedSpace N] [SigmaCompactSpace N]
  [NeZero (Module.finrank ℝ F)]

/-- If the step is at most half of the remaining radial room, the next
point stays in the ball and retains at least half of the original cutoff. -/
private theorem radial_cutoff_step {R u v a : ℝ} (hR : 0 < R)
    (hu : u ≤ R) (ha : a ≤ R / 2) (hv : v ≤ u + a * max 0 (1 - u / R)) :
    v ≤ R ∧ max 0 (1 - u / R) ≤ 2 * max 0 (1 - v / R) := by
  have hs : 0 ≤ 1 - u / R := sub_nonneg.mpr ((div_le_one hR).mpr hu)
  rw [max_eq_right hs] at hv ⊢
  have ht := hv.trans (add_le_add_right (mul_le_mul_of_nonneg_right ha hs) u)
  have ht' : v ≤ (u + R) / 2 := ht.trans_eq (by field_simp; ring)
  have hvR : v ≤ R := by linarith only [ht', hu]
  refine ⟨hvR, ?_⟩
  rw [max_eq_right (sub_nonneg.mpr ((div_le_one hR).mpr hvR))]
  field_simp
  linarith only [ht']

private theorem weight_cutoff_comparison {u v L : ℝ} (hv : 0 ≤ v) (hL : 0 < L)
    (hu : 0 ≤ u) (huv : u ≤ 2 * v) {k m : ℕ} (hk : k ≤ m) :
    weight u L k ≤ 2 ^ m * weight v L k := by
  dsimp only [weight]
  calc
    u ^ k * L ^ (k ^ 2) ≤ (2 * v) ^ k * L ^ (k ^ 2) := by gcongr
    _ ≤ 2 ^ m * (v ^ k * L ^ (k ^ 2)) := by
      rw [mul_pow, mul_assoc]
      gcongr
      norm_num

private theorem local_weighted_step {c u L b₀ b₂ a : ℝ} (hu : 0 < u)
    (hL : 0 < L) (i : ℕ)
    (h : a ≤ c * (2 * (b₀ / weight u L i) / (2 * L * (u * L ^ (2 * i + 1))) +
      (b₂ / weight u L (i + 2)) * (2 * L * (u * L ^ (2 * i + 1))) / 2)) :
    L * (a * weight u L (i + 1)) ≤ c * (b₀ + b₂) := by
  let d := u * L ^ (2 * i + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hw : 0 < weight u L i := by dsimp only [weight]; positivity
  have hnext : weight u L (i + 1) = weight u L i * d := weight_succ u L i
  have hlast : weight u L (i + 2) = weight u L (i + 1) * (d * L ^ 2) := by
    rw [weight_succ u L (i + 1), show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
    dsimp only [d]
    ring
  change a ≤ c * (2 * (b₀ / weight u L i) / (2 * L * d) +
    (b₂ / weight u L (i + 2)) * (2 * L * d) / 2) at h
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (by rw [hnext]; positivity)) hL.le).trans_eq
  rw [hlast, hnext]
  field_simp

/-- On a complete connected slice the two endpoint bounds already bound
every intermediate derivative. A compact ball and a distance cutoff make
the finite order maximum argument valid without global intermediate bounds. -/
private theorem bounded_intermediate_on_complete (g : SmoothRiemannianMetric J N)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} {A B : ℝ} (hA : ∀ y, √(normSq0S g y s (W y)) ≤ A)
    (hB : ∀ y, √(normSq0S g y (s + m) (iterCov g s W m y)) ≤ B) (j : ℕ) (hj : j ≤ m) :
    ∃ D : ℝ, ∀ p : N, √(normSq0S g p (s + j) (iterCov g s W j p)) ≤ D := by
  let c := √(Module.finrank ℝ F : ℝ)
  let L := 2 * (2 ^ m * c) + 1
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 ≤ (2 : ℝ) ^ m * c := by positivity
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [hd]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let R := 4 * L ^ (2 * m + 2)
  have hR : 0 < R := by dsimp only [R]; positivity
  let U := fun (k : ℕ) (y : N) => √(normSq0S g y (s + k) (iterCov g s W k y))
  have hU (k) : Continuous (U k) := Real.continuous_sqrt.comp
    (DifferentialGeometry.PDE.RicciFlow.normSq0S_continuous g (iterCov g s W k))
  refine ⟨max A (B * L ^ (m ^ 2)), ?_⟩
  intro p
  let d := fun (x y : N) => (riemannianEDistOf g x y).toReal
  have dtri (x y z : N) : d x z ≤ d x y + d y z := by
    rw [← ENNReal.toReal_add (riemannianEDistOf_ne_top g x y) (riemannianEDistOf_ne_top g y z)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨riemannianEDistOf_ne_top g x y, riemannianEDistOf_ne_top g y z⟩)
      (riemannianEDistOf_triangle g x y z)
  have dball (x y : N) {r : ℝ} (hr : 0 ≤ r) :
      riemannianEDistOf g x y ≤ ENNReal.ofReal r ↔ d x y ≤ r := by
    rw [← ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top g x y) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr]
  let K := {y : N | riemannianEDistOf g p y ≤ ENNReal.ofReal R}
  have hK : IsCompact K := hg.closedEBall_isCompact p R
  have hp : p ∈ K := by simp [K, riemannianEDistOf_self]
  let χ := fun y : N => max 0 (1 - d p y / R)
  have hχ (y : N) : 0 ≤ χ y := le_max_left _ _
  have hχ1 (y : N) : χ y ≤ 1 := max_le zero_le_one (by
    have hn : 0 ≤ d p y / R := div_nonneg ENNReal.toReal_nonneg hR.le
    linarith only [hn])
  have hχp : χ p = 1 := by simp [χ, d, riemannianEDistOf_self]
  have hdcont : Continuous (d p) :=
    continuous_iff_continuousAt.mpr fun y =>
      (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g p y)).comp
        (Geometry.Riemannian.continuous_riemannianEDist g p).continuousAt
  have hχcont : Continuous χ :=
    continuous_const.max (continuous_const.sub (hdcont.div_const _))
  let f := fun (k : ℕ) (y : N) => U k y * weight (χ y) L k
  have hfc (k) : Continuous (f k) :=
    (hU k).mul ((hχcont.pow _).mul continuous_const)
  choose z hz hmax using fun k => hK.exists_isMaxOn ⟨p, hp⟩ (hfc k).continuousOn
  let b := fun k => f k (z k)
  have hb (k : ℕ) : 0 ≤ b k := by
    dsimp only [b, f, U, weight]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg (hχ _) _) (pow_nonneg hL.le _))
  have hpoint (k : ℕ) (y : N) (hy : y ∈ K) : f k y ≤ b k := (isMaxOn_iff.mp (hmax k)) y hy
  have hrec (i : ℕ) (hi : i + 2 ≤ m) : L * b (i + 1) ≤ (2 ^ m * c) * (b i + b (i + 2)) := by
    let x := z (i + 1)
    have hx : d p x ≤ R := (dball p x hR.le).mp (hz _)
    by_cases hu : χ x = 0
    · have hbx : b (i + 1) = 0 := by
        change U (i + 1) x * weight (χ x) L (i + 1) = 0
        simp [hu, weight]
      rw [hbx, mul_zero]
      exact mul_nonneg hd (add_nonneg (hb _) (hb _))
    have hu' : 0 < χ x := lt_of_le_of_ne (hχ x) (Ne.symm hu)
    let a := 2 * L ^ (2 * i + 2)
    let r := 2 * L * (χ x * L ^ (2 * i + 1))
    have hr : 0 < r := by dsimp only [r]; positivity
    have hre : r = a * χ x := by dsimp only [r, a]; rw [pow_succ L (2 * i + 1)]; ring
    have ha : a ≤ R / 2 := by
      have hpow := pow_le_pow_right₀ hL1 (show 2 * i + 2 ≤ 2 * m + 2 by omega)
      dsimp only [a, R]
      linarith only [hpow]
    have hloc (k : ℕ) (hk : k ≤ m) (y : N) (hy : riemannianEDistOf g x y ≤ ENNReal.ofReal r) :
        U k y ≤ 2 ^ m * b k / weight (χ x) L k := by
      have hy' := (dtri p x y).trans (add_le_add_right ((dball x y hr.le).mp hy) _)
      rw [hre] at hy'
      obtain ⟨hyR, hhalf⟩ := radial_cutoff_step hR hx ha hy'
      have hh := weight_cutoff_comparison (hχ y) hL (hχ x) hhalf hk
      apply (le_div_iff₀ (show 0 < weight (χ x) L k by dsimp only [weight]; positivity)).mpr
      calc
        U k y * weight (χ x) L k ≤ U k y * (2 ^ m * weight (χ y) L k) :=
          mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
        _ = 2 ^ m * f k y := by dsimp only [f]; ring
        _ ≤ 2 ^ m * b k := mul_le_mul_of_nonneg_left
          (hpoint k y ((dball p y hR.le).mpr hyR)) (by positivity)
    have ht := gradient_norm_le_on_ball g hg (iterCov g s W i) x hr
      (hloc i (by omega)) (hloc (i + 2) hi)
    have hw := local_weighted_step (c := c) hu' hL i ht
    apply hw.trans_eq
    ring
  have h0 : b 0 ≤ A := by simpa [b, f, weight, U] using! hA (z 0)
  have hm : b m ≤ B * L ^ (m ^ 2) := by
    have hw : weight (χ (z m)) L m ≤ L ^ (m ^ 2) := by
      dsimp only [weight]
      exact mul_le_of_le_one_left (pow_nonneg hL.le _) (pow_le_one₀ (hχ _) (hχ1 _))
    exact mul_le_mul (hB _) hw (by dsimp only [weight]; positivity [hχ (z m)])
      ((Real.sqrt_nonneg _).trans (hB p))
  have hbar : 2 * (2 ^ m * c) < L := by dsimp only [L]; linarith
  have htop := (max_le_of_neighbors hd hbar b (hb 0) hrec j hj).trans (max_le_max h0 hm)
  have hw1 : 1 ≤ weight (χ p) L j := by simpa [hχp, weight] using one_le_pow₀ hL1 (n := j ^ 2)
  exact ((le_mul_of_one_le_right (Real.sqrt_nonneg _) hw1).trans (hpoint j p hp)).trans htop
-- End of bounded_intermediate_on_complete

/-- On a complete connected manifold the zeroth- and m-th-order bounds alone
control every intermediate covariant derivative in supremum norm. -/
theorem norm_iterCov_interpolation_of_complete (g : SmoothRiemannianMetric J N)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m) {A B : ℝ}
    (hA : ∀ x, √(normSq0S g x s (W x)) ≤ A)
    (hB : ∀ x, √(normSq0S g x (s + m) (iterCov g s W m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) (x : N) :
    √(normSq0S g x (s + j) (iterCov g s W j x)) ≤
      (2 * √(Module.finrank ℝ F : ℝ)) ^ (j * (m - j)) *
        A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let : Nonempty N := ⟨x⟩
  exact norm_iterCov_le_of_bounded g hg W hm
    (bounded_intermediate_on_complete g hg W hA hB) hA hB j hj x
-- End of norm_iterCov_interpolation_of_complete

end CompleteSlices

section CompactSlices

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [T2Space N] [J.Boundaryless] [CompactSpace N]
  [NeZero (Module.finrank ℝ F)]

omit [J.Boundaryless] [NeZero (Module.finrank ℝ F)] in
private theorem bounded_iterCov_on_compact (g : SmoothRiemannianMetric J N) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s) (j : ℕ) :
    BddAbove (range (fun x : N => √(normSq0S g x (s + j) (iterCov g s W j x)))) :=
  (isCompact_range (Real.continuous_sqrt.comp
    (DifferentialGeometry.PDE.RicciFlow.normSq0S_continuous g (iterCov g s W j)))).bddAbove

/-- On a compact manifold, smoothness automatically bounds all intermediate
derivatives. Only the two endpoint bounds are hypotheses of this estimate. -/
theorem norm_iterCov_interpolation_of_compact (g : SmoothRiemannianMetric J N) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m) {A B : ℝ}
    (hA : ∀ x, √(normSq0S g x s (W x)) ≤ A)
    (hB : ∀ x, √(normSq0S g x (s + m) (iterCov g s W m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) (x : N) :
    √(normSq0S g x (s + j) (iterCov g s W j x)) ≤
      (2 * √(Module.finrank ℝ F : ℝ)) ^ (j * (m - j)) *
        A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let : Nonempty N := ⟨x⟩
  apply norm_iterCov_le_of_bounded g (RiemannianMetricComplete.of_compact _) W hm _ hA hB j hj x
  intro k _
  obtain ⟨D, hD⟩ := bounded_iterCov_on_compact g W k
  exact ⟨D, fun y => hD ⟨y, rfl⟩⟩
-- End of norm_iterCov_interpolation_of_compact

/-- For each order below m, endpoint decay at order zero and a bounded m-th
derivative give decay with (1−j/m) times the zeroth-order exponent. -/
theorem iterCov_decay_of_finite_order_bound {l : Filter ℝ}
    (g : ℝ → SmoothRiemannianMetric J N) {s : ℕ}
    (W : ℝ → Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m) {A B β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x s (W σ x)) ≤ A * Real.exp (-β * σ))
    (htop : ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + m) (iterCov (g σ) s (W σ) m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + j) (iterCov (g σ) s (W σ) j x)) ≤
        D * Real.exp (-(β * (1 - (j : ℝ) / m)) * σ) := by
  let q := (j : ℝ) / m
  let L := (2 * √(Module.finrank ℝ F : ℝ)) ^ (j * (m - j))
  let D := L * A ^ (1 - q) * B ^ q
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨D, mul_nonneg (mul_nonneg hL (Real.rpow_nonneg hA _)) (Real.rpow_nonneg hB _), ?_⟩
  filter_upwards [hzero, htop] with σ h₀ hmσ
  intro x
  have h := norm_iterCov_interpolation_of_compact (g σ) (W σ) hm h₀ hmσ j hj x
  apply h.trans_eq
  change L * (A * Real.exp (-β * σ)) ^ (1 - q) * B ^ q = D * Real.exp (-(β * (1 - q)) * σ)
  rw [Real.mul_rpow hA (Real.exp_pos _).le, ← Real.exp_mul]
  dsimp only [D]
  rw [show - β * σ * (1 - q) = -(β * (1 - q)) * σ by ring]
  ring
-- End of iterCov_decay_of_finite_order_bound

/-- If all higher derivative orders are uniformly bounded, every fixed
derivative retains any chosen exponent strictly below the original one.
The exponent may be chosen before the derivative order. -/
theorem iterCov_decay_with_arbitrary_loss {l : Filter ℝ} (hl : ∀ᶠ σ in l, 0 ≤ σ)
    (g : ℝ → SmoothRiemannianMetric J N) {s : ℕ}
    (W : ℝ → Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {A β : ℝ} (hA : 0 ≤ A)
    (hzero : ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x s (W σ x)) ≤ A * Real.exp (-β * σ))
    (hhigher : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + m) (iterCov (g σ) s (W σ) m x)) ≤ B)
    {γ : ℝ} (hγ : γ < β) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + j) (iterCov (g σ) s (W σ) j x)) ≤ D * Real.exp (-γ * σ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (j : ℝ) (β * j / (β - γ)))
  have hjm : (j : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hpos : 0 < m := by exact_mod_cast (Nat.cast_nonneg j).trans_lt hjm
  have hj : j ≤ m := by exact_mod_cast hjm.le
  have he : β * j < (m : ℝ) * (β - γ) :=
    (div_lt_iff₀ (sub_pos.mpr hγ)).mp ((le_max_right _ _).trans_lt hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hpos
  have hγ' : γ < β * (1 - (j : ℝ) / m) := by
    field_simp [hm'.ne']
    nlinarith only [he]
  obtain ⟨B, hB, htop⟩ := hhigher m
  obtain ⟨D, hD, hrate⟩ := iterCov_decay_of_finite_order_bound g W hpos hA hB hzero htop j hj
  refine ⟨D, hD, ?_⟩
  filter_upwards [hrate, hl] with σ hσ ht
  intro x
  apply (hσ x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hγ'.le) ht
-- End of iterCov_decay_with_arbitrary_loss

end CompactSlices

end RicciFlow.TensorInterpolation

end

end

section

/-! # A common spatial derivative decay rate in logarithmic time -/

open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open SolutionOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hD hpos in
/-- Every exponent strictly below the zeroth-order exponential speed rate
works simultaneously for all spatial derivative orders, each with its own
constant and throughout the same logarithmic half-line. -/
theorem remainingTimeMetric_speed_common_exponent {b K C β : ℝ} (hb : 0 < b)
    (hβ : 0 < β) (hreg : ∀ σ ≥ 0, logObservationTime T b σ ∈ P.D.regular)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K)
    (hspeed : ∀ σ ≥ 0, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x 2 (remainingTimeMetricSpeed g x)) ≤ C * Real.exp (-β * σ))
    {γ : ℝ} (hγ : γ < β) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ σ ≥ 0, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x (2 + j) (iterCov g 2 (remainingTimeMetricSpeed g) j x)) ≤
        A * Real.exp (-γ * σ) := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  let G := P.S.remainingTimeMetric T b hb
  let V := fun σ => remainingTimeMetricSpeed (G σ)
  let l := Filter.principal (Ici (0 : ℝ))
  have hl : ∀ᶠ σ in l, 0 ≤ σ := eventually_principal.mpr fun _ ht => ht
  have hz : ∀ᶠ σ in l, ∀ x : M, √(normSq0S (G σ) x 2 (V σ x)) ≤
      max 0 C * Real.exp (-β * σ) := by
    apply eventually_principal.mpr
    intro σ hσ x
    exact (hspeed σ hσ x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hh (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ σ in l, ∀ x : M,
      √(normSq0S (G σ) x (2 + k) (iterCov (G σ) 2 (V σ) k x)) ≤ B := by
    obtain ⟨A, hA, hk⟩ := remainingTimeMetric_speed_derivatives_on_halfLine hT hM hpos P hD
      hb hβ hreg hscalar hspeed k
    refine ⟨A, hA, eventually_principal.mpr ?_⟩
    intro σ hσ x
    apply (hk σ hσ x).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hσ
  obtain ⟨A, hA, h⟩ := _root_.RicciFlow.TensorInterpolation.iterCov_decay_with_arbitrary_loss
    hl G V (le_max_left _ _) hz hh hγ j
  exact ⟨A, hA, eventually_principal.mp h⟩
-- End of remainingTimeMetric_speed_common_exponent

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # One positive convergence exponent at all spatial derivative orders -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open SolutionOn
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hpos hD in
/-- One round metric on the original manifold. A single positive exponent
below the zeroth-order threshold works at all fixed derivative orders, and all
these estimates use the same regular logarithmic clock and limiting metric. -/
theorem hamilton_remainingTime_common_exponent :
    ∃ b : ℝ, ∃ hb : 0 < b, ∃ β : ℝ, 0 < β ∧
      (∀ σ ≥ 0, logObservationTime T b σ ∈ P.D.regular) ∧ ∃ L : SmoothRiemannianMetric I M,
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ γ : ℝ, 0 < γ → γ < β → ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ σ ≥ 0, ∀ x : M,
        let G := P.S.remainingTimeMetric T b hb
        metricDerivNorm j (G σ) L (G 0) x ≤ A * Real.exp (-γ * σ) := by
  classical
  let : I.Boundaryless := hM.2.2.1
  let : Nonempty M := hM.2.1.toNonempty
  obtain ⟨b, hb, β, C, hβ, _, hreg, hspeed⟩ := hamilton_logarithmic_speed_bound P hT hM hpos hD
  have hnear := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) (1 / 2) (by norm_num)
  have hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ 2 := by
    filter_upwards [hnear] with t ht x
    have he : |(T - t) * P.S.scalar t x - 3 / 2| < 1 / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using ht x
    linarith only [(abs_lt.mp he).2]
  let G := P.S.remainingTimeMetric T b hb
  let v := fun σ => remainingTimeMetricSpeed (G σ)
  have hv : _root_.RicciFlow.Geometry.Metric.IsMetricVelocity G v := fun σ hσ =>
    P.S.remainingTimeMetricSpeed_hasDerivAt P.isSmooth.isSolution hb (hreg σ hσ)
  have hfamily := P.S.remainingTimeMetric_family_smooth P.isSmooth.isSolution hb (hreg 0 le_rfl)
  have hnhds := logarithmicRegularInterval_regular_mem_nhds P.D T b hreg
  have endpoint (γ : ℝ) (hγ : 0 < γ) (hlt : γ < β) :
      ∃ L : SmoothRiemannianMetric I M, ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧
        ∀ σ ≥ 0, ∀ x : M, metricDerivNorm j (G σ) L (G 0) x ≤ A * Real.exp (-γ * σ) := by
    choose A hA hbound using remainingTimeMetric_speed_common_exponent hT hM hpos P hD
      hb hβ hreg hscalar hspeed hlt
    have hm : _root_.RicciFlow.Geometry.Metric.HasMovingVelocityBounds G v
        (fun j σ => A j * Real.exp (-γ * σ)) := hbound
    exact hm.exists_smooth_metric_limit_of_exponential (β := fun _ => γ) hv hfamily
      hnhds hA (fun _ => hγ) antitone_const
  obtain ⟨L, hL⟩ := endpoint (β / 2) (half_pos hβ) (half_lt_self hβ)
  have hconv := metricCInfConvergenceOn_of_exponential G L (G 0) (γ := fun _ => β / 2)
    (fun _ => half_pos hβ) hL univ
  have hd : Tendsto (remainingDuration b) atTop (𝓝 0) := by
    change Tendsto (fun σ : ℝ => b * Real.exp (-σ)) atTop (𝓝 0)
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := b)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have ht : Tendsto (logObservationTime T b) atTop (𝓝[<] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun σ => sub_lt_self T (remainingDuration_pos hb σ))⟩
    simpa only [sub_zero, logObservationTime] using! (tendsto_const_nhds (x := T)).sub hd
  have hK (x : M) (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
      sectionalCurvature L x v w = 1 / 4 := by
    have hgeom := (hconv 2).tendsto_sectionalCurvature hM.1.isCompact_univ (mem_univ x) v w hvw
    have hplane : Tendsto (fun σ : ℝ => sectionalCurvature (G σ) x v w) atTop (𝓝 (1 / 4)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [ht.eventually (eventually_remainingTime_sectional_close_to_quarter
        P hT hM hpos hD hε)] with σ hσ
      have he := hσ x v w hvw
      have heq : T - logObservationTime T b σ = remainingDuration b σ := by
        dsimp [logObservationTime]
        ring
      rw [heq] at he
      simpa only [Real.dist_eq, G, remainingTimeMetric, sectionalCurvature_scaleMetric,
        inv_inv] using he
    exact tendsto_nhds_unique hgeom (hplane.comp tendsto_natCast_atTop_atTop)
  refine ⟨b, hb, β, hβ, hreg, L, hK, fun γ hγ hlt => ?_⟩
  obtain ⟨Lγ, hLγ⟩ := endpoint γ hγ hlt
  have hconvγ := metricCInfConvergenceOn_of_exponential G Lγ (G 0) (γ := fun _ => γ)
    (fun _ => hγ) hLγ univ
  have heq : Lγ = L := by
    apply SmoothRiemannianMetric.ext_inner
    intro x u v
    exact tendsto_nhds_unique ((hconvγ 0).tendsto_inner hM.1.isCompact_univ (mem_univ x) u v)
      ((hconv 0).tendsto_inner hM.1.isCompact_univ (mem_univ x) u v)
  rwa [heq] at hLγ
-- End of hamilton_remainingTime_common_exponent

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # One normalized-time decay rate for every spatial derivative -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold VolumeNormalization SolutionOn
open scoped _root_.Topology _root_.Manifold ContDiff

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hpos hD in
/-- For the actual volume-normalized clock, a single positive exponential
rate works for all spatial orders, on the original manifold and in a fixed
reference metric. The constants may depend on the order. -/
theorem hamilton_volume_normalized_clock_common_rate :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := volume g₀
    let hV : 0 < V := volume_pos _
    let c (s : ℝ) := factor V (P.S.remainingTimeMetric T T hT s)
    ∀ θ : ℝ ≃o ℝ, θ 0 = 0 → (∀ s ≥ 0, θ s = clock c s) →
      ∃ N ref : SmoothRiemannianMetric I M, ∃ η : ℝ, 0 < η ∧ volume N = V ∧
        (∀ (p x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
          sectionalCurvature N x u v =
            (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ)) ∧
        ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in atTop, ∀ x,
          metricDerivNorm j (metric V hV
            (P.S.base.metric (logObservationTime T T (θ.symm τ)))) N ref x ≤
              C * Real.exp (-η * τ) := by
  classical
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  let V := volume g₀
  have hV : 0 < V := volume_pos _
  have hn : 0 < Module.finrank ℝ E := hM.2.2.2 ▸ (by decide : 0 < 3)
  dsimp only
  intro θ hθ0 hθ
  obtain ⟨φ, _, hφ, _, _, J, hJ, hupper⟩ := hamilton_exists_normalized_clock P hT hM hpos hD
  have hu (τ : ℝ) (hτ : 0 ≤ τ) : τ / J ≤ θ.symm τ := by
    have hs : 0 ≤ θ.symm τ :=
      θ.le_iff_le.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
    have he : φ.symm τ = θ.symm τ := by
      apply φ.injective
      rw [φ.apply_symm_apply, hφ _ hs, ← hθ _ hs, θ.apply_symm_apply]
    exact (div_le_iff₀ hJ).mpr (by simpa only [he, mul_comm J] using hupper τ hτ)
  obtain ⟨b, hb, β, hβ, _, L, hsec, hL⟩ :=
    hamilton_remainingTime_common_exponent P hT hM hpos hD
  let γ := β / 2
  have hγ : 0 < γ := half_pos hβ
  let G := P.S.remainingTimeMetric T b hb
  let ref := G 0
  let N := metric V hV L
  let c₀ := factor V L
  let K := c₀⁻¹ * (1 / 4 : ℝ)
  have hK : 0 < K := mul_pos (inv_pos.mpr (factor_pos hV L)) (by norm_num)
  have hplane (x : M) (u v : TangentSpace I x) (hi : LinearIndependent ℝ ![u, v]) :
      sectionalCurvature N x u v = K := by
    dsimp only [N, metric]; rw [sectionalCurvature_scaleMetric, hsec x u v hi]
  have hvolume : volume N = V := volume_metric hn hV L
  refine ⟨N, ref, γ / J, div_pos hγ hJ, hvolume, ?_, ?_⟩
  · intro p x u v hi
    rw [hplane x u v hi]
    have h := _root_.RicciFlow.RoundCurvatureScale.curvature_of_round_volume hM.2.2.2 N p hK hplane
    change _ = (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * volume N)) ^ (2 / 3 : ℝ) at h
    simpa only [hvolume] using h
  · intro j
    let e (s : ℝ) := Real.exp (-γ * s)
    have he : Tendsto e atTop (𝓝 0) := by
      simpa only [e, neg_mul, Function.comp_def, id_eq] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)
    have hepos : ∀ᶠ s in atTop, 0 ≤ e s := Eventually.of_forall fun _ => (Real.exp_pos _).le
    have hbound (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ s in atTop, ∀ x,
        metricDerivNorm k (G s) L ref x ≤ A * e s := by
      obtain ⟨A, hA, hh⟩ := hL γ hγ (half_lt_self hβ) k
      exact ⟨A, hA, (eventually_ge_atTop (0 : ℝ)).mono hh⟩
    obtain ⟨A, hA, hzero⟩ := hbound 0
    obtain ⟨D, hD₁, hj⟩ := hbound j
    obtain ⟨C, hC, hnorm⟩ := exists_normalized_error_of_metric_errors hn hV G L ref he hepos
      (Eventually.of_forall fun _ => le_rfl) hA hzero j hD₁ hj
    let d := Real.log (T / b)
    let σ (τ : ℝ) := θ.symm τ - d
    have hs : Tendsto σ atTop atTop :=
      by simpa only [σ, sub_eq_add_neg] using
           tendsto_atTop_add_const_right atTop (-d) θ.symm.tendsto_atTop
    refine ⟨C * Real.exp (γ * d), mul_nonneg hC (Real.exp_pos _).le, ?_⟩
    filter_upwards [hs.eventually hnorm, eventually_ge_atTop (0 : ℝ)] with τ hh hτ x
    have htime : remainingDuration b (σ τ) = remainingDuration T (θ.symm τ) := by
      dsimp only [remainingDuration, σ]
      rw [neg_sub, Real.exp_sub, show Real.exp d = T / b from Real.exp_log (div_pos hT hb),
        Real.exp_neg]
      field_simp
    have hmetric : metric V hV (G (σ τ)) =
        metric V hV (P.S.base.metric (logObservationTime T T (θ.symm τ))) := by
      dsimp only [G, remainingTimeMetric]
      rw [metric_scaleMetric hn hV, logObservationTime, htime]
      rfl
    have hrate : -γ * θ.symm τ ≤ -(γ / J) * τ := by
      calc -γ * θ.symm τ ≤ -γ * (τ / J) :=
             mul_le_mul_of_nonpos_left (hu τ hτ) (neg_nonpos.mpr hγ.le)
           _ = _ := by ring
    have hsplit : e (σ τ) = Real.exp (γ * d) * Real.exp (-γ * θ.symm τ) := by
      rw [← Real.exp_add]; dsimp only [e, σ]; congr 1; ring
    have hhx := hh x
    rw [hmetric, hsplit, ← mul_assoc] at hhx
    exact hhx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate)
      (mul_nonneg hC (Real.exp_pos _).le))
-- End of hamilton_volume_normalized_clock_common_rate

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Volume and mean scalar at the initial boundary of a smooth metric family -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set MeasureTheory Filter DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The ratio of the moving and fixed volume forms is smooth even within
the time boundary, since both coordinate densities are positive. -/
theorem JointMetricSmoothOn.density {J : Set ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn J g) (q : SmoothRiemannianMetric I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => riemannianVolumeDensity q (g z.1) z.2) (J ×ˢ univ) := by
  intro p hp
  let a := p.2
  let e := trivializationAt E (TangentSpace I) a
  have hx : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  have hG := chartGramMatrix_joint_contMDiffOn g J hg a
  have hn := chartDensity_family_contMDiffOn g a hG
  have hd := (chartDensity_contMDiffOn (I := I) q a).comp
    (contMDiffOn_snd (I := 𝓘(ℝ, ℝ)) (s := J ×ˢ e.baseSet)) (fun _ h => h.2)
  have hh := hn.div₀ hd fun z hz => (chartDensity_pos q a hz.2).ne'
  have hW : Set.prod (univ : Set ℝ) e.baseSet ∈ 𝓝 p :=
    (isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ _, hx⟩
  apply (contMDiffWithinAt_inter hW).mp
  apply (hh p ⟨hp.1, hx⟩).mono (fun z hz => ⟨hz.1.1, hz.2.2⟩) |>.congr_of_mem
  · exact fun z hz => riemannianVolumeDensity_apply_of_mem_chart_source q (g z.1) a hz.2.2
  · exact ⟨hp, mem_of_mem_nhds hW⟩
-- End of JointMetricSmoothOn.density

omit [CompactSpace M] in
/-- The coordinate formula for scalar curvature is smooth in the metric
and its spatial two-jet, also at an endpoint of the time set. -/
theorem JointMetricSmoothOn.scalar {J : Set ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn J g) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => metricScalarAt (g z.1) z.2) (J ×ˢ univ) := by
  intro p hp
  let e := extChartAt I p.2
  have hsrc := mem_extChartAt_source (I := I) p.2
  have hW : Set.prod (univ : Set ℝ) e.source ∈ 𝓝 p :=
    (isOpen_univ.prod (isOpen_extChartAt_source (I := I) p.2)).mem_nhds ⟨mem_univ _, hsrc⟩
  apply (contMDiffWithinAt_inter hW).mp
  let U := J ×ˢ (univ : Set M) ∩ ((univ : Set ℝ) ×ˢ e.source)
  have harg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (z.1, e z.2)) U p :=
    contMDiffWithinAt_fst.prodMk (contMDiffAt_extChartAt.comp p contMDiffAt_snd).contMDiffWithinAt
  have htarget : interior e.target = e.target := (isOpen_extChartAt_target (I := I) p.2).interior_eq
  have hmap : MapsTo (fun z : ℝ × M => (z.1, e z.2)) U (J ×ˢ interior e.target) :=
    fun _ h => ⟨h.1.1, htarget.symm ▸ e.map_source h.2.2⟩
  have hc := (chartScalar_contDiffOn_of_contMDiffOn g hg p.2).contMDiffOn
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hc
  have hh := (hc _ (hmap ⟨hp, mem_of_mem_nhds hW⟩)).comp p harg hmap
  exact hh.congr_of_mem (fun z hz => congrArg (metricScalarAt (g z.1)) (e.left_inv hz.2.2).symm)
    ⟨hp, mem_of_mem_nhds hW⟩
-- End of JointMetricSmoothOn.scalar

omit [I.Boundaryless] in
/-- Integrating against the moving volume preserves all time derivatives
up to either endpoint of the compact interval. -/
theorem JointMetricSmoothOn.integral {B : ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 B) g) {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => f z.1 z.2) (Icc 0 B ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (g s)) (Icc 0 B) := by
  let q := g 0
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have h := (hg.density q).mul hf
  have hswap : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : M × ℝ => (z.2, z.1)) (univ ×ˢ Icc 0 B) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  apply (contDiffOn_integral_of_jointContMDiffOn_Icc μ
    (fun x s => riemannianVolumeDensity q (g s) x * f s x)
    (h.comp hswap (fun _ h => ⟨h.2, h.1⟩))).congr
  intro s _
  simpa only [smul_eq_mul] using
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g s) (f s)
-- End of JointMetricSmoothOn.integral

omit [I.Boundaryless] in
/-- The actual Riemannian volume, including the initial time. -/
theorem JointMetricSmoothOn.volume {B : ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 B) g) :
    ContDiffOn ℝ ∞ (fun s => VolumeNormalization.volume (g s)) (Icc 0 B) := by
  simpa only [VolumeNormalization.volume, integral_const, smul_eq_mul, mul_one] using
    hg.integral (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
-- End of JointMetricSmoothOn.volume

/-- The actual mean scalar curvature, including the initial time. -/
theorem JointMetricSmoothOn.averageScalar [Nonempty M] {B : ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 B) g) :
    ContDiffOn ℝ ∞ (fun s => VolumeNormalization.averageScalar (g s)) (Icc 0 B) :=
  (hg.integral hg.scalar).div hg.volume fun s _ => (volume_pos (g s)).ne'
-- End of JointMetricSmoothOn.averageScalar

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volume normalization of classical ordinary Ricci flow through its initial time -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set Filter DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M]

/-- A scalar clock solving a smooth autonomous ODE is smooth within any
time set with unique derivatives. In particular the result includes the two
endpoints of a nondegenerate closed interval. -/
theorem contDiffOn_of_hasDerivWithinAt_comp {U J : Set ℝ} (hU : UniqueDiffOn ℝ U)
    {t b : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ b J) (hm : MapsTo t U J)
    (hd : ∀ s ∈ U, HasDerivWithinAt t (b (t s)) U s) : ContDiffOn ℝ ∞ t U := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun s hs => (hd s hs).differentiableWithinAt, by simp, ?_⟩
    exact ((hb.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp ih hm).congr
      fun s hs => (hd s hs).derivWithin (hU s hs)
-- End of contDiffOn_of_hasDerivWithinAt_comp

omit [CompleteSpace E] [I.Boundaryless] in
/-- The multiplier defining the prescribed volume is smooth up to the
initial time as a function of the actual Riemannian volume. -/
theorem JointMetricSmoothOn.factor {A V : ℝ} (hV : 0 < V) {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 A) g) :
    ContDiffOn ℝ ∞ (fun s => VolumeNormalization.factor V (g s)) (Icc 0 A) := by
  have h : ContDiffOn ℝ ∞ (fun s => V / VolumeNormalization.volume (g s)) (Icc 0 A) :=
    contDiffOn_const.div hg.volume fun _ _ => (volume_pos _).ne'
  exact h.rpow_const_of_ne fun _ _ => (div_pos hV (volume_pos _)).ne'
-- End of JointMetricSmoothOn.factor

variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
  {A B V : ℝ} (hV : 0 < V) (hA : 0 < A)
  (hg : JointMetricSmoothOn (Icc 0 A) S.base.metric) (hr : Ioo 0 A ⊆ D.regular)

include hS hV hA hg hr in
/-- Continuity of the differentiated multiplier and the mean scalar
extends the usual volume evolution to both endpoints of an ordinary window. -/
theorem factor_hasDerivWithinAt_Icc (s : ℝ) (hs : s ∈ Icc 0 A) :
    HasDerivWithinAt (fun r => factor V (S.base.metric r))
      ((2 / (Module.finrank ℝ E : ℝ)) * factor V (S.base.metric s) *
        averageScalar (S.base.metric s)) (Icc 0 A) s := by
  let a (r : ℝ) := factor V (S.base.metric r)
  let r (t : ℝ) := averageScalar (S.base.metric t)
  let n := (Module.finrank ℝ E : ℝ)
  have ha : ContDiffOn ℝ ∞ a (Icc 0 A) := hg.factor hV
  have hmean : ContinuousOn r (Icc 0 A) := hg.averageScalar.continuousOn
  have hd := uniqueDiffOn_Icc hA
  have hi : EqOn (derivWithin a (Icc 0 A)) (fun t => 2 / n * a t * r t) (Ioo 0 A) :=
    fun t ht => (factor_hasDerivAt S hS hV (hr ht)).hasDerivWithinAt.derivWithin
      (hd t ⟨ht.1.le, ht.2.le⟩)
  have he := hi.of_subset_closure (ha.derivWithin hd (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).continuousOn
    ((continuousOn_const.mul ha.continuousOn).mul hmean) Ioo_subset_Icc_self
    (by rw [closure_Ioo hA.ne])
  exact ((ha.differentiableOn (by simp)) s hs).hasDerivWithinAt.congr_deriv (he hs)
-- End of factor_hasDerivWithinAt_Icc

include hS hA hg hr in
/-- Normalizing a classical ordinary flow by its genuine Riemannian volume
and a clock with the reciprocal volume speed gives a classical normalized
flow, including its right derivative at the starting time. -/
theorem classicalNormalizedOn_of_ordinary_clock
    (hPDE : ∀ s ∈ Icc 0 A, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
        (-2 * metricRicciAt (S.base.metric s) x (vec2 v w)) (Icc 0 A) s)
    (hB : 0 < B) {t : ℝ → ℝ} (hm : MapsTo t (Icc 0 B) (Icc 0 A))
    (hd : ∀ τ ∈ Icc 0 B, HasDerivWithinAt t (factor V (S.base.metric (t τ)))⁻¹ (Icc 0 B) τ) :
    IsClassicalNormalizedOn (fun τ => metric V hV (S.base.metric (t τ))) B := by
  let a (r : ℝ) := factor V (S.base.metric r)
  have ha (r : ℝ) : 0 < a r := factor_pos hV _
  have hsm : ContDiffOn ℝ ∞ a (Icc 0 A) := hg.factor hV
  have ht := contDiffOn_of_hasDerivWithinAt_comp (uniqueDiffOn_Icc hB)
    (hsm.inv fun r _ => (ha r).ne') hm hd
  refine ⟨?_, ?_⟩
  · unfold JointMetricSmoothOn
    apply metricCLMSection_jointContMDiffOn_of_chartGram_on
      (fun τ => metric V hV (S.base.metric (t τ))) (Icc 0 B)
    intro x i j
    let W := (trivializationAt E (TangentSpace I) x).baseSet
    have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Prod.fst : ℝ × M → ℝ) (Icc 0 B ×ˢ W) := contMDiff_fst.contMDiffOn
    have hfmap : MapsTo (Prod.fst : ℝ × M → ℝ) (Icc 0 B ×ˢ W) (Icc 0 B) := fun _ h => h.1
    have hscale := (hsm.comp ht hm).contMDiffOn.comp hf hfmap
    have htime := ht.contMDiffOn.comp hf hfmap
    have hmap : MapsTo (fun p : ℝ × M => (t p.1, p.2)) (Icc 0 B ×ˢ W) (Icc 0 A ×ˢ W) :=
      fun _ h => ⟨hm h.1, h.2⟩
    have hGram := (chartGramMatrix_joint_contMDiffOn S.base.metric _ hg x i j).comp
      (htime.prodMk contMDiff_snd.contMDiffOn) hmap
    simpa only [metric, chartGramMatrix_apply, scaleMetric_inner] using! hscale.mul hGram
  · intro τ hτ x v w
    let g := S.base.metric (t τ)
    let c := a (t τ)
    have hf := factor_hasDerivWithinAt_Icc S hS hV hA hg hr (t τ) (hm hτ)
    have hcoef := hPDE (t τ) (hm hτ) x v w
    apply ((hf.mul hcoef).comp τ (hd τ hτ) hm).congr_deriv
    simp only [metric, metricRicciAt_scaleMetric, averageScalar_scale, scaleMetric_inner]
    change ((2 / (Module.finrank ℝ E : ℝ)) * c * averageScalar g * g.inner x v w +
      c * (-2 * metricRicciAt g x (vec2 v w))) * c⁻¹ =
        -2 * metricRicciAt g x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * (c⁻¹ * averageScalar g) * (c * g.inner x v w)
    have hc : c ≠ 0 := (ha (t τ)).ne'
    field_simp [hc]
    ring
-- End of classicalNormalizedOn_of_ordinary_clock

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator

omit [Nonempty M] in
/-- For a family jointly smooth through time zero, a late exponential
estimate for a fixed spatial derivative extends to all forward times by
enlarging only its multiplicative constant. -/
theorem exponential_metric_error_on_halfLine (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ B > 0, JointMetricSmoothOn (Icc 0 B) g)
    (N ref : SmoothRiemannianMetric I M) (j : ℕ) (η : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ᶠ t in atTop, ∀ x, metricDerivNorm j (g t) N ref x ≤ C * Real.exp (-η * t)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ≥ 0, ∀ x, metricDerivNorm j (g t) N ref x ≤ D * Real.exp (-η * t) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hh
  let B := max 1 A
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let F (z : ℝ × M) := metricDerivNorm j (g z.1) N ref z.2
  have hc : ContinuousOn F (Icc 0 B ×ˢ univ) := by
    apply metricDerivNorm_joint_continuousOn g (fun _ => N) (fun _ => ref) _ j
    intro x _
    refine ⟨(extChartAt I x).target, isOpen_extChartAt_target x, mem_extChartAt_target x,
      Subset.rfl, fun i k => ⟨chartGramOnE_joint_contDiffOn g _ (hg B hB) x i k, ?_, ?_⟩⟩
    · exact (chartGramOnE_contDiffOn N x i k).comp contDiffOn_snd (fun _ h => h.2)
    · exact (chartGramOnE_contDiffOn ref x i k).comp contDiffOn_snd (fun _ h => h.2)
  have hw : Continuous (fun z : ℝ × M => Real.exp (η * z.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image (hc.mul hw.continuousOn)
  refine ⟨max C K, hC.trans (le_max_left _ _), fun t ht x => ?_⟩
  by_cases h : t ≤ B
  · have hk : F (t, x) * Real.exp (η * t) ≤ K := hK ⟨(t, x), ⟨⟨ht, h⟩, mem_univ x⟩, rfl⟩
    have hl := mul_le_mul_of_nonneg_right (hk.trans (le_max_right C K)) (Real.exp_pos (-η * t)).le
    rwa [mul_assoc, ← Real.exp_add, (by ring : η * t + -η * t = 0), Real.exp_zero, mul_one] at hl
  · exact (hA t ((le_max_right 1 A).trans (le_of_not_ge h)) x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
-- End of exponential_metric_error_on_halfLine

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Hamilton's unique classical normalized flow and its smooth round limit -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold VolumeNormalization SolutionOn
open scoped _root_.Topology _root_.Manifold ContDiff

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) {T : ℝ} (hT : 0 < T)
  (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀)
  (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

include hM hpos hD in
/-- The genuine all-time normalized clock preserves classical regularity at
zero whenever the initial ordinary flow is classical. Different extensions
of the clock to negative time give exactly the same right derivative. -/
theorem hamilton_classical_normalized_clock
    (hg : JointMetricSmoothOn (Ico 0 T) P.S.base.metric)
    (hPDE : ∀ t ∈ Ico 0 T, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (P.S.base.metric r).inner x v w)
        (-2 * metricRicciAt (P.S.base.metric t) x (vec2 v w)) (Ici 0) t) :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := volume g₀
    let hV : 0 < V := volume_pos _
    let c (s : ℝ) := factor V (P.S.remainingTimeMetric T T hT s)
    ∀ θ : ℝ ≃o ℝ, θ 0 = 0 → (∀ s ≥ 0, θ s = clock c s) →
      ∀ B > 0, IsClassicalNormalizedOn (fun τ => metric V hV
        (P.S.base.metric (logObservationTime T T (θ.symm τ)))) B := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  let V := volume g₀
  have hV : 0 < V := volume_pos _
  dsimp only
  intro θ hθ0 hθ B hB
  obtain ⟨φ, _, hφ, _, hφd, _⟩ := hamilton_exists_normalized_clock P hT hM hpos hD
  have hσ (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ θ.symm τ :=
    θ.le_iff_le.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
  have hi (τ : ℝ) (hτ : 0 ≤ τ) : θ.symm τ = φ.symm τ := by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ _ (hσ _ hτ), ← hθ _ (hσ _ hτ), θ.apply_symm_apply]
  let t (τ : ℝ) := logObservationTime T T (θ.symm τ)
  have hstart : t 0 = 0 := by
    have hzero : θ.symm 0 = 0 := (congrArg θ.symm hθ0.symm).trans (θ.symm_apply_apply 0)
    simp [t, logObservationTime, remainingDuration, hzero]
  have htime : StrictMono t := by
    intro x y hxy
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (neg_lt_neg (θ.symm.strictMono hxy))) hT) T
  have hA : 0 < t B := hstart ▸ htime hB
  have hAT : t B < T := sub_lt_self T (remainingDuration_pos hT _)
  have hsub : Icc 0 (t B) ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt hAT⟩
  have hm : MapsTo t (Icc 0 B) (Icc 0 (t B)) :=
    fun _ h => ⟨hstart ▸ htime.monotone h.1, htime.monotone h.2⟩
  have hreg : Ioo 0 (t B) ⊆ P.D.regular := by
    rw [hD]
    exact fun _ h => ⟨h.1, h.2.trans hAT⟩
  refine classicalNormalizedOn_of_ordinary_clock P.S P.isSmooth.isSolution hV hA
    (hg.mono (Set.prod_mono hsub Subset.rfl)) hreg ?_ hB hm ?_
  · intro s hs x v w
    exact (hPDE s (hsub hs) x v w).mono fun r hr => hr.1
  · intro τ hτ
    have hder := (hφd τ hτ.1).hasDerivWithinAt (s := Icc 0 B)
    rw [← hi τ hτ.1] at hder
    exact hder.congr_of_mem (fun r hr => congrArg (logObservationTime T T) (hi r hr.1)) hτ
-- End of hamilton_classical_normalized_clock

include hM hpos in
/-- From every closed connected positive-Ricci three-metric there is a
classical normalized solution from time zero, unique on every finite time
window. This very solution converges exponentially in each spatial derivative
to one smooth round metric of its initial volume. -/
theorem exists_unique_classical_normalized_flow_converging_to_round_metric :
    letI : CompactSpace M := hM.1
    letI : Nonempty M := hM.2.1.toNonempty
    let V := volume g₀
    ∃ g : ℝ → SmoothRiemannianMetric I M,
      g 0 = g₀ ∧ (∀ B > 0, IsClassicalNormalizedOn g B) ∧
      (∀ B > 0, ∀ f : ℝ → SmoothRiemannianMetric I M,
        IsClassicalNormalizedOn f B → f 0 = g₀ → EqOn f g (Icc 0 B)) ∧
      (∀ τ ≥ 0, volume (g τ) = V) ∧
      ∃ N ref : SmoothRiemannianMetric I M, ∃ η : ℝ, 0 < η ∧ volume N = V ∧
        (∀ (p x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
          sectionalCurvature N x u v =
            (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ)) ∧
        ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ≥ 0, ∀ x,
          metricDerivNorm j (g τ) N ref x ≤ C * Real.exp (-η * τ) := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨T, hT, P, hD, hg, hright⟩ := exists_classical_hamilton_finite_time_flow hM g₀ hpos
  obtain ⟨θ, hθ0, hc, h0, _, hv, _, _⟩ :=
    hamilton_volume_normalized_flow_converges_exponentially P hT hM hpos hD
  have hclass := hamilton_classical_normalized_clock P hT hM hpos hD hg hright θ hθ0 hc
  have hn : 0 < Module.finrank ℝ E := hM.2.2.2 ▸ (by decide : 0 < 3)
  obtain ⟨N, ref, η, hη, hvol, hsec, hlim⟩ :=
    hamilton_volume_normalized_clock_common_rate P hT hM hpos hD θ hθ0 hc
  refine ⟨_, h0, hclass, ?_, hv, N, ref, η, hη, hvol, hsec, ?_⟩
  · intro B hB f hf hf0
    exact normalized_flow_forward_unique hB hn hf (hclass B hB) (hf0.trans h0.symm)
  · intro j
    obtain ⟨C, hC, hlate⟩ := hlim j
    exact exponential_metric_error_on_halfLine _ (fun B hB => (hclass B hB).smooth)
      N ref j η hC hlate
-- End of exists_unique_classical_normalized_flow_converging_to_round_metric

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

/-
The following license applies to the identified passages adapted from DifferentialGeometry.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

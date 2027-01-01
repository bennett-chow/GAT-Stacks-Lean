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
import DifferentialGeometry.Geometry.Metric.Convergence.ScalingLimit
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectional
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarMinimum
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import Mathlib.Topology.Order.Compact
import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciStructuralDifference
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn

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
open scoped Manifold ContDiff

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
open scoped Manifold ContDiff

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
open scoped Manifold ContDiff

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
open scoped Manifold ContDiff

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
open scoped Manifold ContDiff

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
open scoped Topology Manifold ContDiff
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
open scoped _root_.Topology Manifold ContDiff Interval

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
open scoped _root_.Topology Manifold ContDiff Interval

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
open scoped _root_.Topology Manifold ContDiff Interval BigOperators RealInnerProductSpace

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
open scoped _root_.Topology Manifold ContDiff Interval BigOperators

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

/-! # Parabolic magnifications on compact time windows before rescaled extinction -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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

/-- Every observation time in a fixed rescaled window tends to the ordinary
singular time from below, uniformly over the window. -/
theorem rescaled_window_enters_left_interval {t q : ℕ → ℝ} {T A B k : ℝ}
    (ht : Tendsto t atTop (𝓝[<] T)) (hk : 0 < k) (hB : B < k)
    (hprod : Tendsto (fun i => (T - t i) * q i) atTop (𝓝 k)) {a : ℝ} (ha : a < T) :
    ∀ᶠ i in atTop, 0 < q i ∧ ∀ s ∈ Icc A B, t i + s / q i ∈ Ioo a T := by
  have htn : Tendsto t atTop (𝓝 T) := ht.mono_right nhdsWithin_le_nhds
  have hu : Tendsto (fun i => T - t i) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub htn
  have hquot := hu.div hprod hk.ne'
  have hq : Tendsto (fun i => (q i)⁻¹) atTop (𝓝 0) := by
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    have hne : T - t i ≠ 0 := (sub_pos.mpr hi).ne'
    change (T - t i) / ((T - t i) * q i) = (q i)⁻¹
    rw [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
  have hmin : Tendsto (fun i => t i + A / q i) atTop (𝓝 T) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using htn.add (hq.const_mul A)
  filter_upwards [ht.eventually self_mem_nhdsWithin,
    hprod.eventually (lt_mem_nhds hk), hprod.eventually (lt_mem_nhds hB),
    hmin.eventually (lt_mem_nhds ha)] with i hi hpos htop hlow
  have hqi : 0 < q i := pos_of_mul_pos_right hpos (sub_pos.mpr hi).le
  refine ⟨hqi, fun s hs => ⟨lt_of_lt_of_le hlow
    (add_le_add_right (div_le_div_of_nonneg_right hs.1 hqi.le) _), ?_⟩⟩
  have hlt := (div_lt_iff₀ hqi).mpr (hs.2.trans_lt htop)
  linarith only [hlt]

include hM hpos hD in
/-- Start with any late times and any marks. On every compact rescaled time
window strictly before 3/2, the actual parabolic magnifications converge, in
all spatial derivatives, uniformly in the observation time and original
point. All sequences give the same shrinking sphere-form solution in the
original coordinates. -/
theorem hamilton_rescaled_windows_spatially_smooth :
    ∃ L ref : SmoothRiemannianMetric I M,
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ (t : ℕ → ℝ) (p : ℕ → M), Tendsto t atTop (𝓝[<] T) →
        ∀ A B : ℝ, ∀ hB : B < 3 / 2, ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ i in atTop, let Q := P.S.scalar (t i) (p i)
            ∃ hQ : 0 < Q, ∀ s : ℝ, ∀ hs : s ∈ Icc A B,
              t i + s / Q ∈ Ioo 0 T ∧ ∀ x : M,
              metricDerivNorm j (scaleMetric Q hQ (P.S.base.metric (t i + s / Q)))
                (scaleMetric (3 / 2 - s) (sub_pos.mpr (hs.2.trans_lt hB)) L) ref x < ε := by
  classical
  let : CompactSpace M := hM.1
  obtain ⟨L, ref, β, hβ, hsec, hrate⟩ :=
    hamilton_remainingTime_round_metric_original_clock P hT hM hpos hD
  refine ⟨L, ref, hsec, ?_⟩
  intro t p ht A B hB j ε hε
  let q := fun i => P.S.scalar (t i) (p i)
  let k : ℝ := 3 / 2
  have hk : 0 < k := by norm_num [k]
  have hw : Tendsto (fun i => (T - t i) * q i) atTop (𝓝 k) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hh := Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) e he
    exact (ht.eventually hh).mono fun i hi => (dist_comm _ _).trans_lt (hi (p i))
  obtain ⟨C, hC, he⟩ := hrate j
  obtain ⟨J, hJ⟩ := metricCovDerivNorm_bddOn isCompact_univ j L ref
  let F := |k| + |A| + 2
  have hF : 0 < F := by dsimp [F]; positivity
  have hpow : Tendsto (fun u : ℝ => C * (T - u) ^ (β / 2 ^ j)) (𝓝[<] T) (𝓝 0) := by
    have hu : Tendsto (fun u : ℝ => T - u) (𝓝[<] T) (𝓝 0) := by
      simpa only [id_eq, sub_self] using (tendsto_const_nhds (x := T)).sub
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio T) (continuousAt_id (x := T)))
    have hg : 0 < β / 2 ^ j := by positivity
    simpa only [Function.comp_def, Real.zero_rpow hg.ne', mul_zero] using
      (((Real.continuous_rpow_const hg.le).continuousAt (x := 0)).tendsto.comp hu).const_mul C
  have hsmall := he.and (hpow.eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * F))))
  obtain ⟨a, ha, hclose⟩ := (nhdsLT_basis T).eventually_iff.mp hsmall
  let J' := |J| + 1
  have hJ' : 0 < J' := by dsimp [J']; positivity
  have htiny := (Metric.tendsto_nhds.mp hw) (min 1 (ε / (2 * J')))
    (lt_min zero_lt_one (by positivity))
  filter_upwards [rescaled_window_enters_left_interval ht hk hB hw (max_lt hT ha), htiny]
    with i hwindow hi
  obtain ⟨hq, hwin⟩ := hwindow
  have hd : |(T - t i) * q i - k| < min 1 (ε / (2 * J')) := hi
  refine ⟨hq, fun s hs => ?_⟩
  let u := t i + s / q i
  have hv := hwin s hs
  have hua : u ∈ Ioo a T := ⟨(le_max_right _ _).trans_lt hv.1, hv.2⟩
  have hu : 0 < T - u := sub_pos.mpr hv.2
  refine ⟨⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩, fun x => ?_⟩
  let c := (T - u) * q i
  have hc : 0 < c := mul_pos hu hq
  have hc' : c = (T - t i) * q i - s := by dsimp [c, u]; field_simp; ring
  have hcF : c ≤ F := by
    rw [hc']; dsimp [F]
    linarith only [(abs_lt.mp (hd.trans_le (min_le_left _ _))).2, le_abs_self k,
      neg_abs_le A, hs.1]
  let G := scaleMetric (T - u)⁻¹ (inv_pos.mpr hu) (P.S.base.metric u)
  have hmetric : scaleMetric (q i) hq (P.S.base.metric u) = scaleMetric c hc G := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [G, scaleMetric_inner]
    dsimp [c]
    field_simp
  have htri := metricDerivNorm_triangle j (scaleMetric c hc G) (scaleMetric c hc L)
    (scaleMetric (k - s) (sub_pos.mpr (hs.2.trans_lt hB)) L) ref x
  rw [metricDerivNorm_scaleMetric_both_left, metricDerivNorm_scaleMetric_same_metric] at htri
  have hdist : |c - (k - s)| = |(T - t i) * q i - k| := by rw [hc']; congr 1; ring
  rw [hdist] at htri
  have hE : metricDerivNorm j G L ref x < ε / (2 * F) :=
    ((hclose hua).1 hu x).trans_lt (hclose hua).2
  have hhalf : F * (ε / (2 * F)) = ε / 2 := by field_simp
  have herr : c * metricDerivNorm j G L ref x < ε / 2 := by
    rw [← hhalf]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcF hE (Real.sqrt_nonneg _) hF
  have hbound : metricCovDerivNorm j L ref x ≤ J' :=
    (hJ x (mem_univ x)).trans (by dsimp [J']; linarith only [le_abs_self J])
  have hhalf' : ε / (2 * J') * J' = ε / 2 := by field_simp
  have hother : |(T - t i) * q i - k| * metricCovDerivNorm j L ref x < ε / 2 := by
    calc _ ≤ |(T - t i) * q i - k| * J' := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
         _ < ε / (2 * J') * J' := mul_lt_mul_of_pos_right (hd.trans_le (min_le_right _ _)) hJ'
         _ = ε / 2 := hhalf'
  change metricDerivNorm j (scaleMetric (q i) hq (P.S.base.metric u)) _ ref x < ε
  rw [hmetric]
  exact htri.trans_lt (by linarith only [herr, hother])
-- End of hamilton_rescaled_windows_spatially_smooth

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-!
# Fixed sectional curvature and its Ricci contraction

The sectional curvature hypothesis specifies the same real constant throughout.
Dependent pairs contribute zero to both the curvature numerator and Gram
determinant, so the all-pair tensor formula has no missing degenerate case.
-/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Gram determinant vanishes on every linearly dependent tangent pair. -/
theorem sectionalCurvatureDenominator_eq_zero_of_not_linearIndependent
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (hdep : ¬ LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvatureDenominator g x v w = 0 := by
  have hnonneg := Riemannian.sectionalCurvatureDenominator_nonneg g x v w
  have hnotpos : ¬ 0 < Riemannian.sectionalCurvatureDenominator g x v w := by
    intro hpos
    exact hdep (Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
      g x v w hpos)
  exact le_antisymm (le_of_not_gt hnotpos) hnonneg

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]

/-- Fixed sectional curvature on genuine planes is equivalent to the all-pair numerator law. -/
theorem sectionalCurvature_eq_iff_metricRm04StandardAt
    (g : SmoothRiemannianMetric I M) (c : ℝ) :
    (∀ x (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = c) ↔
      ∀ x (v w : TangentSpace I x), metricRm04StandardAt g x v w w v =
        c * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w) := by
  constructor
  · intro hsec x v w
    by_cases hLI : LinearIndependent ℝ ![v, w]
    · have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
        simpa only [Riemannian.sectionalCurvatureDenominator_def] using
          Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
      have hcurv := hsec x v w hLI
      rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div] at hcurv
      simpa only [pow_two] using (div_eq_iff hden.ne').mp hcurv
    · rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hLI]
      have hden := sectionalCurvatureDenominator_eq_zero_of_not_linearIndependent g x v w hLI
      simp only [Riemannian.sectionalCurvatureDenominator_def, pow_two] at hden
      rw [hden, mul_zero]
  · intro hnum x v w hLI
    have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
      simpa only [Riemannian.sectionalCurvatureDenominator_def] using
        Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
    rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div, hnum]
    simpa only [pow_two] using mul_div_cancel_right₀ c hden.ne'

variable [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

/-- Constant sectional curvature contracts to the actual Ricci tensor with the exact constant. -/
theorem ricciTensor_of_sectionalCurvature_eq
    (g : SmoothRiemannianMetric I M) (c : ℝ)
    (hsec : ∀ x (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = c)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor g x v w = ((Module.finrank ℝ E : ℝ) - 1) * c * g.inner x v w :=
  ricci_of_sec g c ((sectionalCurvature_eq_iff_metricRm04StandardAt g c).mp hsec) x v w

end DifferentialGeometry.Geometry.Curvature

end

end

section

/-! # The actual parabolic magnifications and the shrinking round target solution -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open Bundle DifferentialGeometry.Tensor.Coordinates
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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

variable (L : SmoothRiemannianMetric I M)

/-- The shrinking target metric at each time before its singular time 3/2. -/
def scalarMarkedRoundMetric (s : ℝ) : SmoothRiemannianMetric I M :=
  if hs : s < 3 / 2 then scaleMetric (3 / 2 - s) (sub_pos.mpr hs) L else L

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem scalarMarkedRoundMetric_eq {s : ℝ} (hs : s < 3 / 2) :
    scalarMarkedRoundMetric L s = scaleMetric (3 / 2 - s) (sub_pos.mpr hs) L := by
  simp only [scalarMarkedRoundMetric, dite_eq_left hs]

/-- Restrict the explicit target to the ordinary time interval [a,3/2). -/
def scalarMarkedRoundSolution (a : ℝ) (ha : a < 3 / 2) :
    SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a (3 / 2) ha) where
  base := { metric := scalarMarkedRoundMetric L }

omit [SigmaCompactSpace M] in
include hM in
/-- A three-dimensional metric L of sectional curvature 1/4 produces the
actual Ricci flow (3/2 - s)L, with a smooth time variable on each such slab. -/
theorem scalarMarkedRoundSolution_isSolutionOn
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      sectionalCurvature L x v w = 1 / 4) {a : ℝ} (ha : a < 3 / 2) :
    IsSolutionOn (scalarMarkedRoundSolution L a ha) := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; norm_num⟩
  apply solutionOn_of_joint ha (scalarMarkedRoundMetric L)
  · intro x₀ i j
    let U := (trivializationAt E (TangentSpace I) x₀).baseSet
    have hgram : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix L x₀ p.2 i j) (Ico a (3 / 2) ×ˢ U) :=
      (chartGramMatrix_entry_contMDiffOn L x₀ i j).comp contMDiffOn_snd (fun _ hp => hp.2)
    have hscale : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => 3 / 2 - p.1) (Ico a (3 / 2) ×ˢ U) :=
      contMDiffOn_const.sub contMDiffOn_fst
    apply (hscale.mul hgram).congr
    intro p hp
    rw [scalarMarkedRoundMetric_eq L hp.1.2]
    simp only [Pi.mul_apply, chartGramMatrix_apply, scaleMetric_inner]
  · intro s hs x v w
    have hric := ricciTensor_of_sectionalCurvature_eq L (1 / 4) hsec x v w
    have hdr := (((hasDerivAt_const s (3 / 2 : ℝ)).sub (hasDerivAt_id s)).mul_const
      (L.inner x v w))
    have heq : (fun r => (scalarMarkedRoundMetric L r).inner x v w) =ᶠ[𝓝 s]
        fun r => (3 / 2 - r) * L.inner x v w := by
      filter_upwards [gt_mem_nhds hs.2] with r hr
      rw [scalarMarkedRoundMetric_eq L hr, scaleMetric_inner]
    have h := hdr.congr_of_eventuallyEq heq
    apply h.hasDerivWithinAt.congr_deriv
    rw [scalarMarkedRoundMetric_eq L hs.2, ricciTensor_scaleMetric, hric, hM.2.2.2]
    norm_num
    ring
-- End of scalarMarkedRoundSolution_isSolutionOn

omit [SigmaCompactSpace M] in
include hM hpos hD in
/-- The scalar height at any chosen mark is a valid magnification scale
throughout the life of the smooth positive-Ricci flow. -/
theorem scalar_pos_at_observation {s : ℝ} (hs : s ∈ P.D.carrier) (p : M) :
    0 < P.S.scalar s p := by
  let : CompactSpace M := hM.1
  let : I.Boundaryless := hM.2.2.1
  have ht : s ∈ Ico 0 T := by simpa only [hD, RealTimeInterval.closedOpen] using hs
  obtain ⟨y, hy⟩ := exists_scalar_le_at_earlier_time_of_compact P.S P.isSmooth.isSolution ht.1
    (fun z hz => by rw [hD]; exact ⟨hz.1, hz.2.trans_lt ht.2⟩)
    (fun z hz => by rw [hD]; exact ⟨hz.1, hz.2.trans ht.2⟩) p
  have hinitial := P.startsAt
  change P.S.base.metric P.D.initial = g₀ at hinitial
  have h0 : P.S.base.metric 0 = g₀ := by simpa only [hD, RealTimeInterval.closedOpen] using hinitial
  have hR := scalar_pos_of_ricci g₀ hM.2.2.2 hpos y
  apply lt_of_lt_of_le _ hy
  change 0 < metricScalarAt (P.S.base.metric 0) y
  rwa [h0]
-- End of scalar_pos_at_observation

/-- The genuine rescaled Ricci flow centered at this marked ordinary time. -/
def markedParabolicFlow (t : ℝ) (p : M) (ht : t ∈ P.D.carrier) :
    SolutionOn (I := I) (M := M) (parabolicInterval P.D t (P.S.scalar t p) ht) :=
  parabolicSolution P.S t (P.S.scalar t p) (scalar_pos_at_observation P hT hM hpos hD ht p) ht

include hM hpos hD in
/-- All hypotheses needed to pass from the uniform spatial estimates to mixed
time and space derivatives are supplied by this one finite singular flow.
The limiting solution and reference metric are independent of the marks,
ordinary observation times, compact set, and chosen window. -/
theorem hamilton_marked_window_solution_data :
    ∃ L ref : SmoothRiemannianMetric I M,
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
        Tendsto t atTop (𝓝[<] T) → ∀ A B : ℝ, ∀ hAB : A < B, ∀ hB : B < 3 / 2,
          let D := fun i => parabolicInterval P.D (t i) (P.S.scalar (t i) (p i)) (hp i)
          let S := fun i => markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
          let ha : A - 1 < 3 / 2 := by linarith only [hAB, hB]
          let G := scalarMarkedRoundSolution L (A - 1) ha
          IsSolutionOn G ∧
          (∀ᶠ i in atTop, IsSolutionOn (S i) ∧
            Icc (A - 1) B ⊆ (D i).carrier ∧ Ioo (A - 1) B ⊆ (D i).regular) ∧
          ∀ (K : Set M), IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
            ∃ N : ℕ, ∀ i ≥ N, ∀ s ∈ Icc A B,
              metricDerivNormSupOn K j ((S i).base.metric s) (G.base.metric s) ref < ε := by
  classical
  obtain ⟨L, ref, hsec, hwin⟩ := hamilton_rescaled_windows_spatially_smooth P hT hM hpos hD
  refine ⟨L, ref, hsec, ?_⟩
  intro t p hp ht A B hAB hB
  let ha : A - 1 < 3 / 2 := by linarith only [hAB, hB]
  let S := fun i => markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
  let G := scalarMarkedRoundSolution L (A - 1) ha
  refine ⟨scalarMarkedRoundSolution_isSolutionOn hM L hsec ha, ?_, ?_⟩
  · filter_upwards [hwin t p ht (A - 1) B hB 0 1 zero_lt_one] with i hi
    obtain ⟨hq, h⟩ := hi
    refine ⟨parabolicSolution_isSolutionOn P.S P.isSmooth.isSolution (t i) _ hq (hp i), ?_, ?_⟩
    · intro s hs
      change t i + s / P.S.scalar (t i) (p i) ∈ P.D.carrier
      rw [congrArg RealTimeInterval.carrier hD]
      exact ⟨(h s hs).1.1.le, (h s hs).1.2⟩
    · intro s hs
      change t i + s / P.S.scalar (t i) (p i) ∈ P.D.regular
      rw [congrArg RealTimeInterval.regular hD]
      exact (h s ⟨hs.1.le, hs.2.le⟩).1
  · intro K _ j ε hε
    have horders : ∀ᶠ i in atTop, ∀ k : Fin (j + 1), ∀ s ∈ Icc A B, ∀ x ∈ K,
        metricDerivNorm k ((S i).base.metric s) (G.base.metric s) ref x < ε / 2 := by
      apply Filter.eventually_all.mpr
      intro k
      filter_upwards [hwin t p ht A B hB k (ε / 2) (half_pos hε)] with i hi s hs x _
      obtain ⟨hq, he⟩ := hi
      change metricDerivNorm k
        (scaleMetric _ hq (P.S.base.metric (t i + s / P.S.scalar (t i) (p i))))
        (scalarMarkedRoundMetric L s) ref x < ε / 2
      rw [scalarMarkedRoundMetric_eq L (hs.2.trans_lt hB)]
      exact (he s hs).2 x
    obtain ⟨N, hN⟩ := eventually_atTop.1 horders
    refine ⟨N, fun i hi s hs => ?_⟩
    apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K j ((S i).base.metric s)
      (G.base.metric s) ref (ε / 2) (half_pos hε).le ?_) (half_lt_self hε)
    exact fun k hk x hx => (hN i hi ⟨k, by omega⟩ s hs x hx).le
-- End of hamilton_marked_window_solution_data

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Smooth spatial convergence on a common Ricci-flow window

First pass a scalar component equation to its uniform limit in integral form.
For actual Ricci flows on possibly different domains, an eventual common window
and uniform spatial convergence to a known solution give every mixed derivative.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology Interval

namespace RicciFlow.SpatialToSpacetime

/-- Pass one component of a differential equation to the limit on a closed interval.
The limit field is initially assumed only to be a pointwise limit of the components. -/
theorem integral_equation_of_component_convergence {a b : ℝ} (hab : a ≤ b)
    {F V : ℕ → ℝ → ℝ} {f v : ℝ → ℝ} (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hV : ∀ n, ContinuousOn (V n) (Icc a b))
    (hd : ∀ n t, t ∈ Ioo a b → HasDerivAt (F n) (V n t) t)
    (hf : ∀ t ∈ Icc a b, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hv : TendstoUniformlyOn V v atTop (Icc a b)) :
    ∀ t ∈ Icc a b, f t - f a = ∫ s in a..t, v s := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu : uIcc a t ⊆ Icc a b := by rwa [uIcc_of_le ht.1]
  have heq (n : ℕ) : ∫ s in a..t, V n s = F n t - F n a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hF n).mono hsub)
      (fun s hs => hd n s ⟨hs.1, hs.2.trans_le ht.2⟩) (((hV n).mono hu).intervalIntegrable)
  have hint := (hv.mono hu).tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun n => (hV n).mono hu)
  have hdiff := (hf t ht).sub (hf a ⟨le_rfl, hab⟩)
  exact tendsto_nhds_unique hdiff (hint.congr fun n => heq n)
-- End of integral_equation_of_component_convergence

/-- The integral identity identifies the derivative of the limiting component even at either
endpoint, with derivatives taken within the time interval. -/
theorem derivative_of_component_convergence {a b : ℝ} (hab : a ≤ b)
    {F V : ℕ → ℝ → ℝ} {f v : ℝ → ℝ} (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hV : ∀ n, ContinuousOn (V n) (Icc a b))
    (hd : ∀ n t, t ∈ Ioo a b → HasDerivAt (F n) (V n t) t)
    (hf : ∀ t ∈ Icc a b, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hv : TendstoUniformlyOn V v atTop (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (v t) (Icc a b) t := by
  have hvc := hv.continuousOn (Eventually.of_forall hV).frequently
  let w := IccExtend hab (fun s : Icc a b => v s)
  have hw : Continuous w := continuous_IccExtend_iff.mpr hvc.domRestrict
  have heq (s : ℝ) (hs : s ∈ Icc a b) : w s = v s := IccExtend_of_mem hab _ hs
  have hfund := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable a t)
    hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hsame (s : ℝ) (hs : s ∈ Icc a b) : f s = f a + ∫ u in a..s, w u := by
    have hi := integral_equation_of_component_convergence hab hF hV hd hf hv s hs
    have he : (∫ u in a..s, w u) = ∫ u in a..s, v u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.1]
      exact fun u hu => heq u ⟨hu.1, hu.2.trans hs.2⟩
    rw [he]
    linarith only [hi]
  rw [← heq t ht]
  exact (hfund.hasDerivWithinAt.const_add (f a)).congr hsame (hsame t ht)
-- End of derivative_of_component_convergence

end RicciFlow.SpatialToSpacetime

open Bundle DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.SpatialToSpacetime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- Identify the time derivative on two fixed tangent vectors of a spatial metric limit.
The candidate limit is a family of smooth spatial metrics; a flow equation for it is a conclusion.
The Ricci convergence is supplied explicitly, as it is by spatial convergence through order two. -/
theorem limit_metric_equation_at_vectors {D : ℕ → RealTimeInterval}
    (S : (n : ℕ) → SolutionOn (I := I) (M := M) (D n)) (hS : ∀ n, IsSolutionOn (S n))
    (G : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hcar : ∀ n, Icc a b ⊆ (D n).carrier) (hreg : ∀ n, Ioo a b ⊆ (D n).regular)
    (x : M) (X Y : TangentSpace I x)
    (hg : ∀ t ∈ Icc a b,
      Tendsto (fun n => ((S n).base.metric t).inner x X Y) atTop (𝓝 ((G t).inner x X Y)))
    (hric : TendstoUniformlyOn (fun n t => -2 * (S n).ricciAt t x (vec2 X Y))
      (fun t => -2 * metricRicciAt (G t) x (vec2 X Y)) atTop (Icc a b))
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => (G s).inner x X Y)
      (-2 * metricRicciAt (G t) x (vec2 X Y)) (Icc a b) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply derivative_of_component_convergence hab.le _ _ _ hg hric t ht
  · intro n
    exact ((hS n).smoothMetric.coeff_cont x X Y).mono (hcar n)
  · intro n
    apply continuousOn_const.mul
    have hc : ContinuousOn (fun s => (S n).ricciAt s x (vec2 X Y)) (D n).carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hS n).ricciCont.eval_continuous (P := {s : ℝ // s ∈ (D n).carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun s => s.2) continuous_const (v := fun i _ => vec2 X Y i)
        (fun _ => continuous_const)
    exact hc.mono (hcar n)
  · intro n s hs
    exact metricDerivAt (S n) (hS n) ⟨s, hreg n hs⟩ x X Y
-- End of limit_metric_equation_at_vectors

omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- One sufficiently late index controls all spatial orders through a specified order,
on the same chart sets and throughout the same time interval. -/
theorem spatial_suprema_of_uniform_orders
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) {J : Set ℝ} {K : Set M}
    (h : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ J, ∀ x ∈ K,
      metricDerivNorm k (g n s) (G s) R x < ε) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ J, metricDerivNormSupOn K r (g n s) (G s) R < ε := by
  have hall : ∀ᶠ n in atTop, ∀ k : Fin (r + 1), ∀ s ∈ J, ∀ x ∈ K,
      metricDerivNorm k (g n s) (G s) R x < ε / 2 :=
    Filter.eventually_all.mpr fun k => h k (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  refine ⟨N, fun n hn s hs => ?_⟩
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K r (g n s) (G s) R
    (ε / 2) (half_pos hε).le ?_) (half_lt_self hε)
  exact fun k hk x hx => (hN n hn ⟨k, by omega⟩ s hs x hx).le
-- End of spatial_suprema_of_uniform_orders

/-- For the original sequence on its eventual common window, convergence of the spatial
metric with every order implies convergence of every fixed mixed chart component.
The limit is an actual Ricci flow, and time derivatives are taken inside the closed window. -/
theorem mixed_convergence_on_eventual_window {D : ℕ → RealTimeInterval} {L : RealTimeInterval}
    (S : (n : ℕ) → SolutionOn (I := I) (M := M) (D n))
    (G : SolutionOn (I := I) (M := M) L) (hG : IsSolutionOn G)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ᶠ n in atTop, IsSolutionOn (S n) ∧
      Icc a b ⊆ (D n).carrier ∧ Ioo a b ⊆ (D n).regular)
    (hGcar : Icc a b ⊆ L.carrier) (hGreg : Ioo a b ⊆ L.regular)
    (R : SmoothRiemannianMetric I M)
    (hspatial : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc c b,
        metricDerivNormSupOn K r ((S n).base.metric s) (G.base.metric s) R < ε)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (r q : ℕ) (slots : Fin 2 → Fin (Module.finrank ℝ E)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q (fun s => metricTensorField ((S n).base.metric s)
            ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q (fun s => metricTensorField (G.base.metric s)
            ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j)
              ((extChartAt I p).symm z))) y‖ ≤ ε := by
  let D' := RealTimeInterval.closed a b (hac.trans hcb).le
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨N, hN⟩ := eventually_atTop.1 hslab
  let Y (i : ℕ) := (S (N + i)).timeRestrict D'
  let Z := G.timeRestrict D'
  have hY (i : ℕ) : IsSolutionOn (Y i) := by
    obtain ⟨hSol, hcar, hreg⟩ := hN (N + i) (Nat.le_add_right N i)
    exact isSolutionOn_timeRestrict hSol hcar hreg
  have hZ : IsSolutionOn Z := isSolutionOn_timeRestrict hG hGcar hGreg
  have hsp (K' : Set M) (hK' : IsCompact K') (k : ℕ) (d : ℝ) (hd : 0 < d) :
      ∃ J : ℕ, ∀ i ≥ J, ∀ s ∈ Icc c b,
        metricDerivNormSupOn K' k ((Y i).base.metric s) (Z.base.metric s) R < d := by
    obtain ⟨J, hJ⟩ := hspatial K' hK' k d hd
    exact ⟨J, fun i hi s hs => hJ (N + i) (by omega) s hs⟩
  obtain ⟨J, hJ⟩ := uniform_ordinary_metric_jets_of_metric_convergence_on_closed_interval
    Y hY Z hZ hac hcb rfl Subset.rfl isCompact_Icc Subset.rfl p
    (isOpen_extChartAt_target (I := I) p) Subset.rfl R hsp hK hKt r q slots ε hε
  refine ⟨N + J, ?_⟩
  intro n hn t ht y hy
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  exact hJ i (by omega) t ht y hy
-- End of mixed_convergence_on_eventual_window

end RicciFlow.SpatialToSpacetime

end

section

/-! # The full spacetime limit of the scalar-marked parabolic magnifications -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open Bundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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
/-- On the fixed manifold, all actual parabolic magnifications by scalar curvature at
arbitrary late marks converge smoothly in space and time to the same shrinking round flow.
The model has scalar curvature one at time zero. The compact set, closed time window
and both derivative orders are chosen after its one limiting metric. -/
theorem hamilton_rescaled_windows_spacetime_smooth :
    ∃ L : SmoothRiemannianMetric I M,
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
        Tendsto t atTop (𝓝[<] T) → ∀ A B : ℝ, ∀ _ : A < B, ∀ _ : B < 3 / 2,
          let S := fun i => markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
          ∀ (z : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I z).target →
            ∀ (r q : ℕ) (slots : Fin 2 → Fin (Module.finrank ℝ E)) (ε : ℝ), 0 < ε →
              ∃ N : ℕ, ∀ i ≥ N, ∀ s ∈ Icc A B, ∀ y ∈ K,
                ‖iteratedFDeriv ℝ r (fun u =>
                    (iteratedDerivWithin q (fun τ => metricTensorField ((S i).base.metric τ)
                      ((extChartAt I z).symm u)) (Icc A B) s)
                      (fun j => chartBasisVecFiber (I := I) z (slots j)
                        ((extChartAt I z).symm u))) y -
                  iteratedFDeriv ℝ r (fun u =>
                    (iteratedDerivWithin q (fun τ => metricTensorField (scalarMarkedRoundMetric L τ)
                      ((extChartAt I z).symm u)) (Icc A B) s)
                      (fun j => chartBasisVecFiber (I := I) z (slots j)
                        ((extChartAt I z).symm u))) y‖ ≤ ε := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; norm_num⟩
  obtain ⟨L, ref, hsec, hdata⟩ := hamilton_marked_window_solution_data P hT hM hpos hD
  refine ⟨L, hsec, ?_⟩
  intro t p hp ht A B hAB hB
  let S := fun i => markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
  let ha : A - 1 < 3 / 2 := by linarith only [hAB, hB]
  let G := scalarMarkedRoundSolution L (A - 1) ha
  obtain ⟨hG, hslab, hsp⟩ := hdata t p hp ht A B hAB hB
  dsimp only
  intro z K hK hKt r q slots ε hε
  apply _root_.RicciFlow.SpatialToSpacetime.mixed_convergence_on_eventual_window
    S G hG (sub_lt_self A zero_lt_one) hAB hslab _ _ ref hsp z hK hKt r q slots ε hε
  · exact fun s hs => ⟨hs.1, hs.2.trans_lt hB⟩
  · exact fun s hs => ⟨hs.1, hs.2.trans hB⟩
-- End of hamilton_rescaled_windows_spacetime_smooth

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

/-! # One power rate on every compact rescaled time window -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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

omit [SigmaCompactSpace M] in
/-- Substitute the ordinary time in an exponential estimate in logarithmic
time. The spatial reference metric is fixed in both estimates. -/
private theorem original_clock_metric_rate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) {b γ B : ℝ} (hb : 0 < b)
    (hB : 0 ≤ B) (j : ℕ) (L : SmoothRiemannianMetric I M)
    (hj : ∀ σ ≥ 0, ∀ x : M, let G := S.remainingTimeMetric T b hb
      metricDerivNorm j (G σ) L (G 0) x ≤ B * Real.exp (-γ * σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ hu : 0 < T - t, ∀ x : M,
      metricDerivNorm j (scaleMetric (T - t)⁻¹ (inv_pos.mpr hu) (S.base.metric t))
        L (S.remainingTimeMetric T b hb 0) x ≤ C * (T - t) ^ γ := by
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
  have hmetric : S.remainingTimeMetric T b hb σ =
      scaleMetric u⁻¹ (inv_pos.mpr hu) (S.base.metric t) := by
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

include hM hpos hD in
/-- All marked magnifications on each compact time window converge with one
positive power of the remaining time, at every spatial derivative order.
The constant can depend on the window and order, and the initial flow fixes
the exponent and both smooth metrics independently of the observers. -/
theorem hamilton_marked_windows_common_spatial_rate :
    ∃ L ref : SmoothRiemannianMetric I M, ∃ γ : ℝ, 0 < γ ∧
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ A B : ℝ, B < 3 / 2 → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
          Tendsto t atTop (𝓝[<] T) → ∀ᶠ i in atTop, ∀ s ∈ Icc A B, ∀ x : M,
            let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
            metricDerivNorm j (S.base.metric s) (scalarMarkedRoundMetric L s) ref x ≤
              C * (T - t i) ^ γ := by
  classical
  let : CompactSpace M := hM.1
  obtain ⟨b, hb, β, hβ, _, L, hsec, hlog⟩ :=
    hamilton_remainingTime_common_exponent P hT hM hpos hD
  obtain ⟨δ, D, _, hδ, _, hD0, _, hscalar⟩ := hamilton_remainingTime_curvature_rate P hT hM hpos hD
  let γ := min (β / 2) (δ / 4)
  have hγ : 0 < γ := lt_min (half_pos hβ) (by positivity)
  have hγβ : γ < β := (min_le_left _ _).trans_lt (half_lt_self hβ)
  let ref := P.S.remainingTimeMetric T b hb 0
  refine ⟨L, ref, γ, hγ, hsec, ?_⟩
  intro A B hB j
  obtain ⟨D₁, hD₁, hjlog⟩ := hlog γ hγ hγβ j
  obtain ⟨C₀, hC₀, htime⟩ := original_clock_metric_rate P.S T hb hD₁ j L hjlog
  obtain ⟨a, ha, hclose⟩ := (nhdsLT_basis T).eventually_iff.mp htime
  obtain ⟨J, hJ⟩ := metricCovDerivNorm_bddOn isCompact_univ j L ref
  let F := (3 : ℝ) + |A|
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨F * C₀ * F ^ γ + D * |J|, by positivity, ?_⟩
  intro t p hp ht
  let q := fun i => P.S.scalar (t i) (p i)
  let k : ℝ := 3 / 2
  have hw : Tendsto (fun i => (T - t i) * q i) atTop (𝓝 k) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hh := Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) e he
    exact (ht.eventually hh).mono fun i hi => (dist_comm _ _).trans_lt (hi (p i))
  filter_upwards [ht.eventually hscalar, ht.eventually self_mem_nhdsWithin,
    ht.eventually (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self T zero_lt_one))),
    hw.eventually (lt_mem_nhds (by norm_num [k] : 1 < k)),
    hw.eventually (gt_mem_nhds (by norm_num [k] : k < 3)),
    rescaled_window_enters_left_interval ht (by norm_num [k] : 0 < k) hB hw ha]
    with i hR hi hu₁ hlo hhi hwindow
  obtain ⟨hqi, hwnd⟩ := hwindow
  change T - 1 < t i at hu₁
  have hu : 0 < T - t i := sub_pos.mpr hi
  have hpower := Real.rpow_le_rpow_of_exponent_ge hu (by linarith only [hu₁] : T - t i ≤ 1)
    (min_le_right (β / 2) (δ / 4))
  have herr : |(T - t i) * q i - k| ≤ D * (T - t i) ^ γ :=
    ((hR (p i)).1).trans (mul_le_mul_of_nonneg_left hpower hD0)
  intro s hs x
  let u := t i + s / q i
  let c := (T - u) * q i
  have hv : 0 < T - u := sub_pos.mpr (hwnd s hs).2
  have hc : 0 < c := mul_pos hv hqi
  have hc' : c = (T - t i) * q i - s := by dsimp [c, u]; field_simp; ring
  have hcF : c ≤ F := by rw [hc']; dsimp [F]; linarith only [hhi, neg_abs_le A, hs.1]
  have htimeU : T - u ≤ F * (T - t i) := by
    apply (le_of_mul_le_mul_right _ hqi)
    calc (T - u) * q i = c := rfl
         _ ≤ F := hcF
         _ ≤ F * ((T - t i) * q i) := le_mul_of_one_le_right hF.le hlo.le
         _ = F * (T - t i) * q i := (mul_assoc _ _ _).symm
  have hpu : (T - u) ^ γ ≤ F ^ γ * (T - t i) ^ γ := by
    rw [← Real.mul_rpow hF.le hu.le]
    exact Real.rpow_le_rpow hv.le htimeU hγ.le
  let G := scaleMetric (T - u)⁻¹ (inv_pos.mpr hv) (P.S.base.metric u)
  have hmetric : scaleMetric (q i) hqi (P.S.base.metric u) = scaleMetric c hc G := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [G, scaleMetric_inner]
    dsimp [c]
    field_simp
  have htri := metricDerivNorm_triangle j (scaleMetric c hc G) (scaleMetric c hc L)
    (scaleMetric (k - s) (sub_pos.mpr (hs.2.trans_lt hB)) L) ref x
  rw [metricDerivNorm_scaleMetric_both_left, metricDerivNorm_scaleMetric_same_metric] at htri
  have hdist : |c - (k - s)| = |(T - t i) * q i - k| := by rw [hc']; congr 1; ring
  rw [hdist] at htri
  have herr₁ : metricDerivNorm j G L ref x ≤ C₀ * (F ^ γ * (T - t i) ^ γ) :=
    (hclose (hwnd s hs) hv x).trans (mul_le_mul_of_nonneg_left hpu hC₀)
  have hj := (hJ x (mem_univ x)).trans (le_abs_self J)
  have h₁ := mul_le_mul hcF herr₁ (Real.sqrt_nonneg _) hF.le
  have h₂ := mul_le_mul herr hj (Real.sqrt_nonneg _) (by positivity)
  change metricDerivNorm j (scaleMetric _ hqi (P.S.base.metric u)) (scalarMarkedRoundMetric L s)
    ref x ≤ _
  rw [hmetric, scalarMarkedRoundMetric_eq L (hs.2.trans_lt hB)]
  exact htri.trans ((add_le_add h₁ h₂).trans_eq (by ring))
-- End of hamilton_marked_windows_common_spatial_rate

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Intrinsic distance under a relative perturbation of the metric -/

noncomputable section

namespace RicciFlow.MetricComparison

open DifferentialGeometry
open scoped ENNReal ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M]

/-- A uniform relative error of the metric tensors gives the two square-root
bounds for the ordinary finite distances between every pair of points. -/
theorem distances_between_square_roots (g h : SmoothRiemannianMetric I M) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (herr : ∀ x v, |h.inner x v v - g.inner x v v| ≤ ε * g.inner x v v) (x y : M) :
    √(1 - ε) * (riemannianEDistOf g x y).toReal ≤ (riemannianEDistOf h x y).toReal ∧
      (riemannianEDistOf h x y).toReal ≤ √(1 + ε) * (riemannianEDistOf g x y).toReal := by
  have lo := le_edistOf_of_quad g h (sub_pos.mpr hε₁) (fun z v => by
    have := (abs_le.mp (herr z v)).1
    linarith) x y
  have hi := edistOf_le_of_quad g h (by linarith : (0 : ℝ) < 1 + ε) (fun z v => by
    have := (abs_le.mp (herr z v)).2
    linarith) x y
  have lo' := ENNReal.toReal_mono (riemannianEDistOf_ne_top h x y) lo
  have hi' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top g x y)) hi
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
    And.intro lo' hi'
-- End of distances_between_square_roots

/-- The same relative error bounds the absolute difference by the reference
distance times that error. Coincident endpoints are allowed. -/
theorem relative_distance_error (g h : SmoothRiemannianMetric I M) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (herr : ∀ x v, |h.inner x v v - g.inner x v v| ≤ ε * g.inner x v v) (x y : M) :
    |(riemannianEDistOf h x y).toReal - (riemannianEDistOf g x y).toReal| ≤
      ε * (riemannianEDistOf g x y).toReal := by
  have ⟨lo, hi⟩ := distances_between_square_roots g h hε hε₁ herr x y
  have hs₀ : 1 - ε ≤ √(1 - ε) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hε₁.le)]
  have hs₁ : √(1 + ε) ≤ 1 + ε := by
    exact (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith [sq_nonneg ε]⟩
  have low := (mul_le_mul_of_nonneg_right hs₀ ENNReal.toReal_nonneg).trans lo
  have high := hi.trans (mul_le_mul_of_nonneg_right hs₁ ENNReal.toReal_nonneg)
  rw [abs_le]
  constructor <;> linarith
-- End of relative_distance_error

end RicciFlow.MetricComparison

end

end

section

/-! # Intrinsic distances on the shrinking round limit -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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
/-- Fix the actual late scalar magnifications. All two-point distances approach
their shrinking round values with one relative power error, uniformly over a
whole window, including arbitrarily close or moving pairs of points. -/
theorem hamilton_rescaled_distances_relative_error :
    ∃ L : SmoothRiemannianMetric I M, ∃ γ : ℝ, 0 < γ ∧
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ A B : ℝ, B < 3 / 2 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
          Tendsto t atTop (𝓝[<] T) → ∀ᶠ i in atTop, ∀ s ∈ Icc A B, ∀ x y : M,
            let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
            let d := (riemannianEDistOf (scalarMarkedRoundMetric L s) x y).toReal
            |(riemannianEDistOf (S.base.metric s) x y).toReal - d| ≤
              (C * (T - t i) ^ γ) * d := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  obtain ⟨L, ref, γ, hγ, hsec, hrate⟩ :=
    hamilton_marked_windows_common_spatial_rate P hT hM hpos hD
  refine ⟨L, γ, hγ, hsec, ?_⟩
  intro A B hB
  obtain ⟨C₀, hC₀, hsp⟩ := hrate A B hB 0
  obtain ⟨J, hJ, heq⟩ := metricUniformEquivalentOn_of_compact L ref
  let b := 3 / 2 - B
  have hb : 0 < b := sub_pos.mpr hB
  let C := 3 * C₀ * J / b
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t p hp ht
  have ht₀ : Tendsto (fun i => T - t i) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub (ht.mono_right nhdsWithin_le_nhds)
  have hsmall : Tendsto (fun i => C * (T - t i) ^ γ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hγ.ne', mul_zero] using
      (((Real.continuous_rpow_const hγ.le).continuousAt (x := 0)).tendsto.comp ht₀).const_mul C
  filter_upwards [hsp t p hp ht, ht.eventually self_mem_nhdsWithin,
    hsmall.eventually (gt_mem_nhds zero_lt_one)] with i hi hti hsmalli
  intro s hs x y
  let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
  let h := scalarMarkedRoundMetric L s
  have hpow := Real.rpow_nonneg (sub_nonneg.mpr (show t i < T from hti).le) γ
  apply _root_.RicciFlow.MetricComparison.relative_distance_error h (S.base.metric s)
    (mul_nonneg hC hpow) hsmalli _ x y
  intro z v
  have hinner : 0 ≤ L.inner z v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (L.pos z v hv).le
  have href : 0 ≤ ref.inner z v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (ref.pos z v hv).le
  have hcomp := (heq z (Set.mem_univ z) v).2
  have hsmallz := hi s hs z
  change metricDerivNorm 0 (S.base.metric s) h ref z ≤ _ at hsmallz
  have hquad := metricQuadFormDiff_le_metricDerivNorm (S.base.metric s) h ref z v
  have hdim : Module.finrank ℝ (TangentSpace I z) = 3 := hM.2.2.2
  rw [hdim, Nat.cast_ofNat] at hquad
  have hmajor : 3 * (C₀ * (T - t i) ^ γ) * (J * L.inner z v v) ≤
      C * (T - t i) ^ γ * h.inner z v v := by
    dsimp [h]
    rw [scalarMarkedRoundMetric_eq L (hs.2.trans_lt hB), scaleMetric_inner]
    have hcancel : C * b = 3 * C₀ * J := by dsimp [C]; field_simp
    calc
      _ = (3 * C₀ * J) * ((T - t i) ^ γ * L.inner z v v) := by ring
      _ = (C * (T - t i) ^ γ * L.inner z v v) * b := by rw [← hcancel]; ring
      _ ≤ (C * (T - t i) ^ γ * L.inner z v v) * (3 / 2 - s) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2 _) (by positivity)
      _ = _ := by ring
  exact hquad.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsmallz (by norm_num)) href).trans
      ((mul_le_mul_of_nonneg_left hcomp (by positivity)).trans hmajor))
-- End of hamilton_rescaled_distances_relative_error

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # The two metric scales on the same Hamilton record slices -/

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

namespace HamiltonPositiveRicci

variable [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  {g₀ : SmoothRiemannianMetric I M} (P : HamiltonFiniteTimeFlow (I := I) g₀)
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  (hpos : positiveRicciMetric g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)

omit [SigmaCompactSpace M] in
include hD hsel in
private theorem record_time_lt_end (j : ℕ) : Q.time j < T := by
  have h := hsel.2.2.1 j
  rw [hD] at h
  exact h.2

omit [SigmaCompactSpace M] in
include hM hD hsel in
/-- The times of any Hamilton record selection approach the singular time from
below, even if the chosen time sequence was not assumed monotone. -/
theorem tendsto_record_time_at_singularity : Tendsto Q.time atTop (𝓝[<] T) := by
  apply (nhdsLT_basis T).tendsto_right_iff.mpr
  intro b hb
  let d := max 0 b
  have hd : d ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT hb⟩
  obtain ⟨_, _, _, _, _, hmax⟩ := exists_scalarHistoryMaximum P hT hM hD hd
  let H := scalarHistoryMaximum P d
  obtain ⟨N, hN⟩ := hsel.2.2.2.1 (H * d + 1)
  refine eventually_atTop.mpr ⟨N, fun i hi => ⟨?_, record_time_lt_end P hT hD Q hsel i⟩⟩
  by_contra! htime
  have ht : Q.time i ≤ d := htime.trans (le_max_right _ _)
  have hq : hamiltonBlowupScale P Q i ≤ H := hmax _ ⟨(hsel.2.1 i).le, ht⟩ (Q.point i)
  have hprod := mul_le_mul hq ht (hsel.2.1 i).le ((hsel.1 i).le.trans hq)
  linarith only [hprod, hN i hi]
-- End of tendsto_record_time_at_singularity

/-- Multiply the scalar-record metric by this factor to measure the same
original slice in units of its remaining time. -/
def recordExtinctionFactor (T : ℝ) (i : ℕ) : ℝ :=
  ((T - Q.time i) * hamiltonBlowupScale P Q i)⁻¹

omit [SigmaCompactSpace M] in
include hD hsel in
/-- The scale-change factor is positive at every selected time. -/
theorem recordExtinctionFactor_pos (i : ℕ) : 0 < recordExtinctionFactor P Q T i :=
  inv_pos.mpr (mul_pos (sub_pos.mpr (record_time_lt_end P hT hD Q hsel i)) (hsel.1 i))

include hM hpos hD hsel in
/-- At the moving marked record point the extinction-scale scalar tends to
three halves. Its reciprocal, the factor between the metrics, tends to two thirds. -/
theorem tendsto_record_extinction_scales :
    Tendsto (fun i => (T - Q.time i) * hamiltonBlowupScale P Q i) atTop (𝓝 (3 / 2)) ∧
      Tendsto (recordExtinctionFactor P Q T) atTop (𝓝 (2 / 3)) := by
  have ht := tendsto_record_time_at_singularity P hT hM hD Q hsel
  have hraw : Tendsto (fun i => (T - Q.time i) * hamiltonBlowupScale P Q i) atTop (𝓝 (3 / 2)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) ε hε
    exact (ht.eventually h).mono fun i hi => (dist_comm _ _).trans_lt (hi (Q.point i))
  refine ⟨hraw, ?_⟩
  change Tendsto (fun i => ((T - Q.time i) * hamiltonBlowupScale P Q i)⁻¹) atTop (𝓝 (2 / 3))
  rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
  exact hraw.inv₀ (by norm_num)
-- End of tendsto_record_extinction_scales

include hM hpos hD hsel in
/-- The original pinching exponent controls the product and the reciprocal
factor at each sufficiently late record with the same positive power of the remaining time. -/
theorem record_extinction_scales_rate :
    ∃ δ A : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ A ∧ ∀ᶠ i in atTop,
      |(T - Q.time i) * hamiltonBlowupScale P Q i - 3 / 2| ≤ A * (T - Q.time i) ^ (δ / 4) ∧
      |recordExtinctionFactor P Q T i - 2 / 3| ≤ A * (T - Q.time i) ^ (δ / 4) := by
  obtain ⟨δ, A, _, hδ, hδ', hA, _, h⟩ := hamilton_remainingTime_curvature_rate P hT hM hpos hD
  refine ⟨δ, A, hδ, hδ', hA, ?_⟩
  have ht := tendsto_record_time_at_singularity P hT hM hD Q hsel
  have hprod := (tendsto_record_extinction_scales P hT hM hpos hD Q hsel).1
  filter_upwards [ht.eventually h, hprod.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))]
    with i hi hu
  let z := (T - Q.time i) * hamiltonBlowupScale P Q i
  have h1 : 1 < z := hu
  have hz : 0 < z := zero_lt_one.trans h1
  have herr : |z - 3 / 2| ≤ _ := (hi (Q.point i)).1
  refine ⟨herr, le_trans ?_ herr⟩
  change |z⁻¹ - 2 / 3| ≤ |z - 3 / 2|
  rw [show z⁻¹ - 2 / 3 = (-(z - 3 / 2)) / (3 / 2 * z) by field_simp; ring,
    abs_div, abs_neg, abs_of_pos (by positivity : 0 < 3 / 2 * z)]
  exact div_le_self (abs_nonneg _) (by linarith only [h1])
-- End of record_extinction_scales_rate

/-- The original metric at a record time, multiplied by the reciprocal of its
remaining lifetime. -/
def recordExtinctionMetric (i : ℕ) : SmoothRiemannianMetric I M :=
  scaleMetric (T - Q.time i)⁻¹ (inv_pos.mpr (sub_pos.mpr (record_time_lt_end P hT hD Q hsel i)))
    (P.S.base.metric (Q.time i))

omit [SigmaCompactSpace M] in
/-- Multiplying the scalar-normalized record metric by the reciprocal
product is exactly the remaining-time-normalized metric on the same manifold. -/
theorem recordExtinctionMetric_eq_scale_record (i : ℕ) :
    recordExtinctionMetric P hT hD Q hsel i =
      scaleMetric (recordExtinctionFactor P Q T i) (recordExtinctionFactor_pos P hT hD Q hsel i)
        ((hamiltonRescaledSolution P Q hsel i).base.metric 0) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [hamiltonRescaledSolution, parabolicSolution_metric]
  simp only [recordExtinctionMetric, recordExtinctionFactor, scaleMetric_inner,
    parabolicTime, zero_div, add_zero]
  field_simp [(hsel.1 i).ne', (sub_pos.mpr (record_time_lt_end P hT hD Q hsel i)).ne']
-- End of recordExtinctionMetric_eq_scale_record

include hM hpos hD hsel in
/-- The extinction-normalized sectional curvatures of the original record
slices already approach one quarter at a uniform positive power rate,
with one threshold for all points and tangent planes. -/
theorem recordExtinctionMetric_sectional_rate :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (recordExtinctionMetric P hT hD Q hsel i) x v w - 1 / 4| ≤
          C * (T - Q.time i) ^ (δ / 4) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, A, B, hδ, hδ', hA, hB, h⟩ := hamilton_remainingTime_curvature_rate P hT hM hpos hD
  refine ⟨δ, B + A / 6, hδ, hδ', by positivity, ?_⟩
  have ht := tendsto_record_time_at_singularity P hT hM hD Q hsel
  have hone : ∀ᶠ t in 𝓝[<] T, T - 1 < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  filter_upwards [ht.eventually h, ht.eventually hone] with i hi ht₁ x v w hiw
  let t := Q.time i
  let u := T - t
  let g := P.S.base.metric t
  let K := sectionalCurvature g x v w
  let R := P.S.scalar t x
  let q := traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x
  have hu : 0 < u := sub_pos.mpr (record_time_lt_end P hT hD Q hsel i)
  have hu₁ : u ≤ 1 := by dsimp only [u, t]; linarith only [ht₁]
  have hd : Module.finrank ℝ (TangentSpace I x) = 3 := hM.2.2.2
  have hk := DimensionThree.sectionalDefect_sq_le_two_thirds_of_independent g x hd v w hiw
  rw [DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hd] at hk
  change (K - R / 6) ^ 2 ≤ 2 / 3 * q at hk
  have hq : 0 ≤ q := by linarith only [hk, sq_nonneg (K - R / 6)]
  have hplane : |K - R / 6| ≤ √q := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hq]
    linarith only [hk, hq]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hu hu₁ (show δ / 4 ≤ δ / 2 by linarith)
  have hscalar : |u * R - 3 / 2| ≤ A * u ^ (δ / 4) := (hi x).1
  have hdef : u * √q ≤ B * u ^ (δ / 4) :=
    (hi x).2.trans (mul_le_mul_of_nonneg_left hpow hB)
  rw [recordExtinctionMetric, sectionalCurvature_scaleMetric, inv_inv]
  change |u * K - 1 / 4| ≤ (B + A / 6) * u ^ (δ / 4)
  calc
    |u * K - 1 / 4| = |u * (K - R / 6) + (u * R - 3 / 2) / 6| := by congr 1; ring
    _ ≤ |u * (K - R / 6)| + |(u * R - 3 / 2) / 6| := abs_add_le _ _
    _ ≤ B * u ^ (δ / 4) + (A * u ^ (δ / 4)) / 6 := by
      rw [abs_mul, abs_of_pos hu, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact add_le_add ((mul_le_mul_of_nonneg_left hplane hu.le).trans hdef)
        (div_le_div_of_nonneg_right hscalar (by norm_num))
    _ = _ := by ring
-- End of recordExtinctionMetric_sectional_rate

variable (A : ℝ) (hA : 0 < A)
  (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
  {a : ℝ} {ha : 0 < a}
  (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha)

/-- The record selected by the i-th admissible comparison map on patch k. -/
def recordIndexOnPatch (k i : ℕ) : ℕ :=
  N + L.subseq (L.pullbacks.subseq (i + L.pullbacks.offset k))

private theorem recordIndexOnPatch_strictMono (k : ℕ) :
    StrictMono (recordIndexOnPatch P hT hD Q hsel A hA N hN L k) :=
  fun _ _ hij => Nat.add_lt_add_left
    (L.strictMono (L.pullbacks.strictMono (Nat.add_lt_add_right hij _))) _

/-- The remaining-time metric pulled back on the original record comparison
patch. The next pairing identity identifies the comparison map at every index. -/
def recordExtinctionPullback (k i : ℕ) : SmoothRiemannianMetric I (L.pullbacks.patch k) :=
  let j := recordIndexOnPatch P hT hD Q hsel A hA N hN L k i
  scaleMetric (recordExtinctionFactor P Q T j) (recordExtinctionFactor_pos P hT hD Q hsel j)
    ((L.pullbacks.pullback k i).base.metric 0)

/-- These are the pullbacks of the actual original metrics in extinction units,
evaluated with the very same maps and tangent maps as in the record limit. -/
theorem recordExtinctionPullback_inner (k i : ℕ) (x : L.pullbacks.patch k)
    (v w : TangentSpace I x) :
    let j := recordIndexOnPatch P hT hD Q hsel A hA N hN L k i
    let f := fun z : L.pullbacks.patch k => L.comparisonMaps.map (i + L.pullbacks.offset k) z
    (recordExtinctionPullback P hT hD Q hsel A hA N hN L k i).inner x v w =
      (recordExtinctionMetric P hT hD Q hsel j).inner (f x)
        (mfderiv I I f x v) (mfderiv I I f x w) := by
  dsimp only
  erw [recordExtinctionMetric_eq_scale_record, recordExtinctionPullback, scaleMetric_inner,
    scaleMetric_inner, L.pullbacks.inner_eq]
  rfl
-- End of recordExtinctionPullback_inner

include hM hpos in
/-- On the same patch, for every compact subset and every finite spatial
derivative order, the remaining-time metrics converge to two thirds of the scalar-one limit. -/
theorem recordLimit_extinctionScale_converges (k : ℕ) (K : Set (L.pullbacks.patch k))
    (hK : IsCompact K) (p : ℕ) :
    MetricCPConvergenceOn K p (recordExtinctionPullback P hT hD Q hsel A hA N hN L k)
      ((scaleMetric (2 / 3 : ℝ) (by norm_num) (L.metric 0)).restrictOpen (L.pullbacks.patch k))
      (L.limit.metric.restrictOpen (L.pullbacks.patch k)) := by
  have hz : (0 : ℝ) ∈ Icc (-a) 0 := ⟨neg_nonpos.mpr ha.le, le_rfl⟩
  have hc : MetricCPConvergenceOn K p (fun i => (L.pullbacks.pullback k i).base.metric 0)
      ((L.metric 0).restrictOpen (L.pullbacks.patch k))
      (L.limit.metric.restrictOpen (L.pullbacks.patch k)) := by
    intro ε hε
    obtain ⟨j, hj⟩ := L.pullbacks.convergence k K hK p ε hε
    exact ⟨j, fun i hi => hj i hi 0 hz⟩
  let f := recordIndexOnPatch P hT hD Q hsel A hA N hN L k
  have ht := (tendsto_record_extinction_scales P hT hM hpos hD Q hsel).2.comp
    (recordIndexOnPatch_strictMono P hT hD Q hsel A hA N hN L k).tendsto_atTop
  have hs := hc.scaleMetric_of_tendsto hK
    (fun i => recordExtinctionFactor_pos P hT hD Q hsel (f i)) (by norm_num : (0 : ℝ) < 2 / 3) ht
  exact hs.change_reference hK (L.limit.metric.restrictOpen (L.pullbacks.patch k))
-- End of recordLimit_extinctionScale_converges

include hM hpos in
/-- Because this limit is compact, one patch carries the convergence on the
entire terminal slice in every spatial derivative order. -/
theorem recordLimit_extinctionScale_global_convergence :
    ∃ k : ℕ, (L.pullbacks.patch k : Set L.limit.M) = univ ∧ ∀ p : ℕ,
      MetricCPConvergenceOn univ p (recordExtinctionPullback P hT hD Q hsel A hA N hN L k)
        ((scaleMetric (2 / 3 : ℝ) (by norm_num) (L.metric 0)).restrictOpen (L.pullbacks.patch k))
        (L.limit.metric.restrictOpen (L.pullbacks.patch k)) := by
  let : CompactSpace L.limit.M := recordLimit_compactSpace hT hM hpos P hD Q hsel A hA N hN L
  obtain ⟨k, hk⟩ := L.compact_subset_patch univ isCompact_univ
  have hfull : (L.pullbacks.patch k : Set L.limit.M) = univ := eq_univ_of_univ_subset hk
  let : CompactSpace (L.pullbacks.patch k) :=
    isCompact_iff_compactSpace.mp (hfull ▸ isCompact_univ)
  exact ⟨k, hfull, fun p => recordLimit_extinctionScale_converges P hT hM hpos hD Q hsel
    A hA N hN L k univ isCompact_univ p⟩
-- End of recordLimit_extinctionScale_global_convergence

include hM hpos in
/-- The same terminal metric in extinction units has scalar curvature three
halves and sectional curvature one quarter on every independent tangent plane. -/
theorem recordLimit_extinctionScale_scalar_and_sectional :
    let h := scaleMetric (2 / 3 : ℝ) (by norm_num) (L.metric 0)
    (∀ x : L.limit.M, metricScalarAt h x = 3 / 2) ∧
      ∀ (x : L.limit.M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature h x v w = 1 / 4 := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨hr, hk⟩ := recordLimit_scalar_and_sectional hT hM hpos P hD Q hsel A hA N hN L
  constructor
  · intro x
    rw [metricScalarAt_scaleMetric, hr]
    norm_num
  · intro x v w hi
    rw [sectionalCurvature_scaleMetric, hk x v w hi]
    norm_num
-- End of recordLimit_extinctionScale_scalar_and_sectional

end HamiltonPositiveRicci

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Uniform scalar and sectional curvature on rescaled windows -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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

private theorem quotient_error {u v a b d E F e : ℝ} (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (he : 0 ≤ e) (hab : |a - b| ≤ E * e)
    (huv : |u - v| ≤ F * e) :
    |a / u - b / v| ≤ (E / d + |b| * F / d ^ 2) * e := by
  have hu₀ := hd.trans_le hu
  have hv₀ := hd.trans_le hv
  have hprod : d ^ 2 ≤ u * v := by
    rw [sq]
    exact mul_le_mul hu hv hd.le hu₀.le
  calc
    |a / u - b / v| = |(a - b) / u + b * (v - u) / (u * v)| := by
      congr 1
      field_simp
      ring
    _ ≤ |(a - b) / u| + |b * (v - u) / (u * v)| := abs_add_le _ _
    _ ≤ (E * e) / d + (|b| * (F * e)) / d ^ 2 := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hu₀, abs_of_pos (mul_pos hu₀ hv₀), abs_sub_comm v u]
      exact add_le_add (div_le_div₀ (by positivity) hab hd hu)
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left huv (abs_nonneg _))
          (sq_pos_of_pos hd) hprod)
    _ = _ := by ring

include hM hpos hD in
/-- Scalar and sectional errors at arbitrary original times, on every plane,
with the same exponent. The constants and rate depend on the given flow. -/
theorem hamilton_remainingTime_scalar_plane_rate :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ x : M,
      |(T - t) * P.S.scalar t x - 3 / 2| ≤ C * (T - t) ^ γ ∧
        ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
          |(T - t) * sectionalCurvature (P.S.base.metric t) x v w - 1 / 4| ≤
            C * (T - t) ^ γ := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, A, B, hδ, _, hA, hB, h⟩ := hamilton_remainingTime_curvature_rate P hT hM hpos hD
  refine ⟨δ / 4, max A (B + A / 6), by positivity, hA.trans (le_max_left _ _), ?_⟩
  filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (sub_lt_self T zero_lt_one))] with t hi ht ht₁
  intro x
  let u := T - t
  have hu : 0 < u := sub_pos.mpr ht
  have hu₁ : u ≤ 1 := by change T - 1 < t at ht₁; dsimp [u]; linarith only [ht₁]
  have hp := Real.rpow_nonneg hu.le (δ / 4)
  refine ⟨(hi x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp), ?_⟩
  intro v w hiw
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  let g := P.S.base.metric t
  let K := sectionalCurvature g x v w
  let R := P.S.scalar t x
  let q := traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x
  have hd : Module.finrank ℝ (TangentSpace I x) = 3 := hM.2.2.2
  have hk := DimensionThree.sectionalDefect_sq_le_two_thirds_of_independent g x hd v w hiw
  rw [DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hd] at hk
  change (K - R / 6) ^ 2 ≤ 2 / 3 * q at hk
  have hq : 0 ≤ q := by linarith only [hk, sq_nonneg (K - R / 6)]
  have hplane : |K - R / 6| ≤ √q := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hq]
    linarith only [hk, hq]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hu hu₁ (show δ / 4 ≤ δ / 2 by linarith)
  have hscalar : |u * R - 3 / 2| ≤ A * u ^ (δ / 4) := (hi x).1
  have hdef : u * √q ≤ B * u ^ (δ / 4) :=
    (hi x).2.trans (mul_le_mul_of_nonneg_left hpow hB)
  change |u * K - 1 / 4| ≤ (B + A / 6) * u ^ (δ / 4)
  calc
    |u * K - 1 / 4| = |u * (K - R / 6) + (u * R - 3 / 2) / 6| := by congr 1; ring
    _ ≤ |u * (K - R / 6)| + |(u * R - 3 / 2) / 6| := abs_add_le _ _
    _ ≤ B * u ^ (δ / 4) + (A * u ^ (δ / 4)) / 6 := by
      rw [abs_mul, abs_of_pos hu, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact add_le_add ((mul_le_mul_of_nonneg_left hplane hu.le).trans hdef)
        (div_le_div_of_nonneg_right hscalar (by norm_num))
    _ = _ := by ring
-- End of hamilton_remainingTime_scalar_plane_rate

include hM hpos hD in
/-- One power controls every scalar and sectional curvature of the actual
rescaled flows throughout every closed window below their limiting singular
time. Points, independent pairs of vectors, times, and marks may all vary. -/
theorem hamilton_marked_windows_scalar_plane_rate :
    ∃ γ : ℝ, 0 < γ ∧ ∀ A B : ℝ, B < 3 / 2 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
        Tendsto t atTop (𝓝[<] T) → ∀ᶠ i in atTop, ∀ s ∈ Icc A B, ∀ x : M,
          let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
          |S.scalar s x - 3 / (3 - 2 * s)| ≤ C * (T - t i) ^ γ ∧
            ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
              |sectionalCurvature (S.base.metric s) x v w - 1 / (6 - 4 * s)| ≤
                C * (T - t i) ^ γ := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨γ, J, hγ, hJ, hall⟩ := hamilton_remainingTime_scalar_plane_rate P hT hM hpos hD
  refine ⟨γ, hγ, ?_⟩
  intro A B hB
  obtain ⟨a, ha, hlate⟩ := (nhdsLT_basis T).eventually_iff.mp hall
  let k : ℝ := 3 / 2
  let d := (k - B) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hB)
  let F := (3 : ℝ) + |A|
  have hF : 0 < F := by dsimp [F]; positivity
  let J₁ := J * F ^ γ
  have hJ₁ : 0 ≤ J₁ := mul_nonneg hJ (Real.rpow_nonneg hF.le _)
  let C := J₁ / d + k * J / d ^ 2
  have hC : 0 ≤ C := by dsimp [C, k]; positivity
  refine ⟨C, hC, ?_⟩
  intro t p hp ht
  let q := fun i => P.S.scalar (t i) (p i)
  have hw : Tendsto (fun i => (T - t i) * q i) atTop (𝓝 k) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hh := Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_remainingTime_mul_scalar P hT hM hpos hD) e he
    exact (ht.eventually hh).mono fun i hi => (dist_comm _ _).trans_lt (hi (p i))
  have hBd : B + d < k := by dsimp [d]; linarith only [hB]
  filter_upwards [ht.eventually hall, ht.eventually self_mem_nhdsWithin,
    hw.eventually (lt_mem_nhds hBd), hw.eventually (lt_mem_nhds (by norm_num [k] : 1 < k)),
    hw.eventually (gt_mem_nhds (by norm_num [k] : k < 3)),
    rescaled_window_enters_left_interval ht (by norm_num [k] : 0 < k) hB hw ha]
    with i hmark hi hlow hlo hhi hwindow
  obtain ⟨hqi, hwnd⟩ := hwindow
  have hu : 0 < T - t i := sub_pos.mpr hi
  let e := (T - t i) ^ γ
  have he : 0 ≤ e := Real.rpow_nonneg hu.le _
  intro s hs x
  let u := t i + s / q i
  let c := (T - u) * q i
  have hv : 0 < T - u := sub_pos.mpr (hwnd s hs).2
  have hc' : c = (T - t i) * q i - s := by dsimp [c, u]; field_simp; ring
  have hdc : d ≤ c := by rw [hc']; linarith only [hlow, hs.2]
  have hds : d ≤ k - s := by dsimp [d]; linarith only [hs.2, hB]
  have hcF : c ≤ F := by rw [hc']; dsimp [F]; linarith only [hhi, neg_abs_le A, hs.1]
  have htimeU : T - u ≤ F * (T - t i) := by
    apply (le_of_mul_le_mul_right _ hqi)
    calc (T - u) * q i = c := rfl
         _ ≤ F := hcF
         _ ≤ F * ((T - t i) * q i) := le_mul_of_one_le_right hF.le hlo.le
         _ = F * (T - t i) * q i := (mul_assoc _ _ _).symm
  have hpu : (T - u) ^ γ ≤ F ^ γ * e := by
    rw [← Real.mul_rpow hF.le hu.le]
    exact Real.rpow_le_rpow hv.le htimeU hγ.le
  have hnum := hlate (hwnd s hs) x
  have hscale : |c - (k - s)| ≤ J * e := by
    rw [hc', sub_sub_sub_cancel_right]
    exact (hmark (p i)).1
  have hbnd : J * (T - u) ^ γ ≤ J₁ * e :=
    (mul_le_mul_of_nonneg_left hpu hJ).trans_eq (mul_assoc _ _ _).symm
  have hmodel : 0 < k - s := hd.trans_le hds
  have hrepl (z : ℝ) : (T - u) * z / c = (q i)⁻¹ * z := by
    dsimp [c]; field_simp
  constructor
  · have h := quotient_error hd hdc hds hJ₁ hJ he (hnum.1.trans hbnd) hscale
    have hm : k / (k - s) = 3 / (3 - 2 * s) := by
      dsimp [k] at hmodel ⊢
      field_simp
    rw [hrepl, ← show (3 : ℝ) / 2 = k from rfl, hm, abs_of_pos (by norm_num [k] : 0 < k)] at h
    rw [markedParabolicFlow, parabolicSolution_scalar]
    exact h
  · intro v w hiw
    have h := quotient_error hd hdc hds hJ₁ hJ he ((hnum.2 v w hiw).trans hbnd) hscale
    have hm : (1 / 4 : ℝ) / (k - s) = 1 / (6 - 4 * s) := by
      apply (div_eq_div_iff hmodel.ne' (by dsimp [k] at hmodel; linarith)).mpr
      dsimp [k]
      ring
    rw [hrepl, hm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
    change |sectionalCurvature (scaleMetric (q i) hqi (P.S.base.metric u)) x v w - _| ≤ _
    rw [sectionalCurvature_scaleMetric]
    refine h.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) he)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num [k] : (1 / 4 : ℝ) ≤ k) hJ) (sq_nonneg _)
-- End of hamilton_marked_windows_scalar_plane_rate

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Interpolating ordinary time derivatives on a closed window -/

noncomputable section

namespace RicciFlow.TimeWindowInterpolation

open Set Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem adjacent_on_interval {f v w : ℝ → F} {a b r A B : ℝ}
    (hdf : ∀ z ∈ Icc a b, HasDerivWithinAt f (v z) (Icc a b) z)
    (hdv : ∀ z ∈ Icc a b, HasDerivWithinAt v (w z) (Icc a b) z)
    (hA : ∀ z ∈ Icc a b, ‖f z‖ ≤ A) (hB : ∀ z ∈ Icc a b, ‖w z‖ ≤ B)
    (hr : 0 < r) (hl : 2 * r ≤ b - a) (x : ℝ) (hx : x ∈ Icc a b) :
    ‖v x‖ ≤ 2 * A / r + B * r := by
  obtain ⟨y, hy, hdist⟩ : ∃ y ∈ Icc a b, |y - x| = r := by
    by_cases hright : x + r ≤ b
    · refine ⟨x + r, ⟨by linarith only [hx.1, hr], hright⟩, ?_⟩
      simp [abs_of_pos hr]
    · refine ⟨x - r, ⟨by linarith, by linarith only [hx.2, hr]⟩, ?_⟩
      simp [abs_of_pos hr]
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  have hdif (z : ℝ) (hz : z ∈ uIcc x y) : ‖v z - v x‖ ≤ B * r := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdv hB
      (convex_Icc a b) hx (hsub hz)
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hB0
    rw [Real.norm_eq_abs, ← hdist]
    rcases le_total x y with hxy | hyx
    · rw [uIcc_of_le hxy] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith only [hz.2]
    · rw [uIcc_of_ge hyx] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
      linarith only [hz.1]
  let rem := fun s : ℝ => f s - s • v x
  have hrem (z : ℝ) (hz : z ∈ uIcc x y) :
      HasDerivWithinAt rem (v z - v x) (uIcc x y) z := by
    simpa only [rem, id_eq, one_smul, Pi.sub_def] using
      ((hdf z (hsub hz)).mono hsub).sub ((hasDerivAt_id z).smul_const (v x)).hasDerivWithinAt
  have hrembound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hrem hdif
    (convex_uIcc x y) (left_mem_uIcc (a := x) (b := y)) (right_mem_uIcc (a := x) (b := y))
  rw [Real.norm_eq_abs, hdist] at hrembound
  have hsubnorm : ‖(y - x) • v x‖ ≤ 2 * A + B * r * r := by
    have hsplit : (y - x) • v x = (f y - f x) - (rem y - rem x) := by
      dsimp [rem]
      rw [sub_smul]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖f y - f x‖ + ‖rem y - rem x‖ := norm_sub_le _ _
      _ ≤ (‖f y‖ + ‖f x‖) + B * r * r := add_le_add (norm_sub_le ..) hrembound
      _ ≤ _ := by linarith only [hA y hy, hA x hx]
  rw [norm_smul, Real.norm_eq_abs, hdist] at hsubnorm
  rw [mul_comm r] at hsubnorm
  have hsubnorm := (le_div_iff₀ hr).2 hsubnorm
  rwa [show (2 * A + B * r * r) / r = 2 * A / r + B * r by field_simp] at hsubnorm

private def weight (h L : ℝ) (i : ℕ) := h ^ i * L ^ (i ^ 2)

private theorem weight_succ (h L : ℝ) (i : ℕ) :
    weight h L (i + 1) = weight h L i * (h * L ^ (2 * i + 1)) := by
  rw [weight, weight, show (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) by ring, pow_add, pow_succ h]
  ring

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


private theorem scale_estimate {m j : ℕ} (hj : j ≤ m) {h A B : ℝ} (hh : 0 < h)
    (a : ℕ → ℝ) (hpos : ∀ i, 0 ≤ a i) (hzero : a 0 ≤ A * h ^ m) (htop : a m ≤ B)
    (hstep : ∀ i, i + 2 ≤ m →
      let l := 2 * 5 * (h * 5 ^ (2 * i + 1))
      a (i + 1) ≤ 2 * a i / l + l * a (i + 2)) :
    a j ≤ max A (B * 5 ^ (m ^ 2)) * h ^ (m - j) := by
  let b := fun i => a i * weight h 5 i
  have hrec (i : ℕ) (hi : i + 2 ≤ m) : 5 * b (i + 1) ≤ 2 * (b i + b (i + 2)) := by
    let d := h * 5 ^ (2 * i + 1)
    have hd : 0 < d := by dsimp [d]; positivity
    have hnext : weight h 5 (i + 1) = weight h 5 i * d := weight_succ h 5 i
    have hlast : weight h 5 (i + 2) = weight h 5 (i + 1) * (d * 5 ^ 2) := by
      rw [weight_succ h 5 (i + 1), show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
      dsimp only [d]
      ring
    have hw : 0 ≤ weight h 5 (i + 1) := by dsimp [weight]; positivity
    have htrial := hstep i hi
    change a (i + 1) ≤ 2 * a i / (2 * 5 * d) + (2 * 5 * d) * a (i + 2) at htrial
    change 5 * (a (i + 1) * weight h 5 (i + 1)) ≤ _
    calc
      _ ≤ 5 * ((2 * a i / (2 * 5 * d) + (2 * 5 * d) * a (i + 2)) *
          weight h 5 (i + 1)) := by gcongr
      _ ≤ 2 * (b i + b (i + 2)) := by
        dsimp only [b]
        rw [hlast, hnext]
        field_simp [hd.ne']
        nlinarith only [mul_nonneg (hpos i)
          (show 0 ≤ weight h 5 i by dsimp [weight]; positivity)]
  have h0 : b 0 = a 0 := by simp [b, weight]
  have hm : b m ≤ (B * 5 ^ (m ^ 2)) * h ^ m := by
    dsimp [b, weight]
    calc
      _ ≤ B * (h ^ m * 5 ^ (m ^ 2)) := by gcongr
      _ = _ := by ring
  have hmax := max_le_of_neighbors (by norm_num : 0 ≤ (2 : ℝ)) (by norm_num : 2 * (2 : ℝ) < 5)
    b (h0.symm ▸ hpos 0) hrec j hj
  have hbar : b j ≤ max A (B * 5 ^ (m ^ 2)) * h ^ m := by
    apply hmax.trans
    rw [max_mul_of_nonneg _ _ (pow_nonneg hh.le m)]
    exact max_le_max (h0 ▸ hzero) hm
  have hlow : a j * h ^ j ≤ b j := by
    dsimp [b, weight]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (pow_nonneg hh.le _)
        (one_le_pow₀ (by norm_num : 1 ≤ (5 : ℝ)))) (hpos j)
  have hfinal := hlow.trans hbar
  rw [← Nat.sub_add_cancel hj, pow_add] at hfinal
  rw [Nat.sub_add_cancel hj] at hfinal
  exact (mul_le_mul_iff_left₀ (pow_pos hh j)).mp (by simpa only [mul_assoc] using hfinal)


/-- At any order j≤m, one sufficiently small length h converts O(h^m) control of the
values and bounded m-th derivatives on a closed interval into O(h^(m-j)) control of
the j-th derivative, including the one-sided endpoints. The constant is independent
of the function and h. -/
theorem derivative_chain_on_closed_window {a b : ℝ} (hab : a < b) (m j : ℕ) (hj : j ≤ m) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (f : ℕ → ℝ → F) (A B : ℝ),
      (∀ k t, t ∈ Icc a b → HasDerivWithinAt (f k) (f (k + 1) t) (Icc a b) t) →
      (∀ t ∈ Icc a b, ‖f 0 t‖ ≤ A * h ^ m) →
      (∀ t ∈ Icc a b, ‖f m t‖ ≤ B) →
      ∀ t ∈ Icc a b, ‖f j t‖ ≤ max A (B * 5 ^ (m ^ 2)) * h ^ (m - j) := by
  let h₀ := (b - a) / (20 * 5 ^ (2 * m + 1))
  have hh₀ : 0 < h₀ := by dsimp only [h₀]; positivity
  refine ⟨h₀, hh₀, ?_⟩
  intro h hh hh' f A B hd hA hB t ht
  let seq := fun k => sSup (range (fun s : Icc a b => ‖f k s‖))
  have ne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
  have hbdd (k : ℕ) : BddAbove (range (fun s : Icc a b => ‖f k s‖)) := by
    have hc : ContinuousOn (f k) (Icc a b) :=
      fun s hs => (hd k s hs).continuousWithinAt
    exact (isCompact_range hc.domRestrict.norm).bddAbove
  have hle (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) : ‖f k s‖ ≤ seq k :=
    le_csSup (hbdd k) ⟨⟨s, hs⟩, rfl⟩
  have hnon (k : ℕ) : 0 ≤ seq k := (norm_nonneg _).trans (hle k t ht)
  apply (hle j t ht).trans
  apply scale_estimate hj hh seq hnon
  · exact csSup_le (range_nonempty _) (fun _ ⟨s, hs⟩ => hs ▸ hA s s.2)
  · exact csSup_le (range_nonempty _) (fun _ ⟨s, hs⟩ => hs ▸ hB s s.2)
  intro i hi
  let r := 2 * 5 * (h * 5 ^ (2 * i + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hl : 2 * r ≤ b - a := by
    have hpow := pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℝ))
      (show 2 * i + 1 ≤ 2 * m + 1 by omega)
    have hz := (le_div_iff₀ (by positivity : 0 < (20 : ℝ) * 5 ^ (2 * m + 1))).mp hh'
    dsimp [r]
    calc
      _ = h * (20 * 5 ^ (2 * i + 1)) := by ring
      _ ≤ h * (20 * 5 ^ (2 * m + 1)) := by gcongr
      _ ≤ _ := hz
  change seq (i + 1) ≤ 2 * seq i / r + r * seq (i + 2)
  apply csSup_le (range_nonempty _)
  rintro _ ⟨s, rfl⟩
  rw [mul_comm r (seq (i + 2))]
  exact adjacent_on_interval (hd i) (hd (i + 1)) (hle i) (hle (i + 2)) hr hl s s.2
-- End of derivative_chain_on_closed_window


/-- A positive zeroth-order power and uniform bounds in every time derivative
give every fixed derivative any common power strictly below the original one.
The constant is chosen before the sequence. -/
theorem uniform_time_derivative_rate {a b β γ A B : ℝ} (hab : a < b) (hβ : 0 < β)
    (hγ : γ < β) (hA : 0 ≤ A) (j : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} (ρ : ℕ → ℝ)
      (f : ℕ → Y → ℕ → ℝ → F), Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i) →
      (∀ᶠ i in atTop, ∀ y k t, t ∈ Icc a b →
        HasDerivWithinAt (f i y k) (f i y (k + 1) t) (Icc a b) t) →
      (∀ᶠ i in atTop, ∀ y t, t ∈ Icc a b → ‖f i y 0 t‖ ≤ A * (ρ i) ^ β) →
      (∀ᶠ i in atTop, ∀ y t, t ∈ Icc a b → ‖f i y m t‖ ≤ B) →
      ∀ᶠ i in atTop, ∀ y t, t ∈ Icc a b → ‖f i y j t‖ ≤ C * (ρ i) ^ γ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (j : ℝ) (β * j / (β - γ)))
  have hjr : (j : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmp : (0 : ℝ) < m := (Nat.cast_nonneg j).trans_lt hjr
  have hm0 : 0 < m := by exact_mod_cast hmp
  have hj : j ≤ m := by exact_mod_cast hjr.le
  have he : β * j < (m : ℝ) * (β - γ) :=
    (div_lt_iff₀ (sub_pos.mpr hγ)).mp ((le_max_right _ _).trans_lt hm)
  have hexp : γ ≤ β / m * (m - j : ℕ) := by
    rw [Nat.cast_sub hj]
    field_simp [hmp.ne']
    nlinarith only [he]
  obtain ⟨h₀, hh₀, hint⟩ := derivative_chain_on_closed_window (F := F) hab m j hj
  let C := max A (B * 5 ^ (m ^ 2))
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨m, hm0, C, hC, ?_⟩
  intro Y ρ f hlim hpos hd hzero htop
  have hp : 0 < β / m := div_pos hβ hmp
  have hsmall : Tendsto (fun i => ρ i ^ (β / m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.comp hlim
  filter_upwards [hpos, hd, hzero, htop, hsmall.eventually_lt_const hh₀,
    hlim.eventually_lt_const zero_lt_one] with i hi hdi hzi hmi hsi hone y t ht
  let h := ρ i ^ (β / m)
  have hh : 0 < h := Real.rpow_pos_of_pos hi _
  have hpower (k : ℕ) : h ^ k = ρ i ^ (β / m * k) := by
    dsimp [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi.le]
  have hz : h ^ m = ρ i ^ β := by rw [hpower, div_mul_cancel₀ _ hmp.ne']
  have hbnd := hint h hh hsi.le (f i y) A B (hdi y)
    (fun u hu => hz ▸ hzi y u hu) (hmi y) t ht
  apply hbnd.trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [hpower]
  exact Real.rpow_le_rpow_of_exponent_ge hi hone.le hexp
-- End of uniform_time_derivative_rate

end RicciFlow.TimeWindowInterpolation

end

end

section

/-! # Spatial chart derivatives and ordinary time derivatives on a closed flow window -/

noncomputable section

namespace RicciFlow.WindowChartTimeJets

open Set Filter DifferentialGeometry DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem time_slice_smooth {V : Set E} {J : Set ℝ} {G : ℝ → E → F}
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V)) {y : E} (hy : y ∈ V) :
    ContDiffOn ℝ ∞ (fun t => G t y) J :=
  hG.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs, hy⟩)

theorem space_time_commute {V : Set E} {a b : ℝ} (hab : a < b) (hV : IsOpen V)
    {G : ℝ → E → F} (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ V))
    (r q : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ y ∈ V, iteratedFDeriv ℝ r (fun z => iteratedDerivWithin q (fun s => G s z) (Icc a b) t) y =
      iteratedDerivWithin q (fun s => iteratedFDeriv ℝ r (G s) y) (Icc a b) t := by
  have hq : (q : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hJ := uniqueDiffOn_Icc hab
  have hacc : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [interior_Icc, closure_Ioo hab.ne]
  induction r with
  | zero =>
    intro y hy
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    exact (iteratedDerivWithin_clm_comp L ((time_slice_smooth hG hy t ht).of_le hq) hJ ht).symm
  | succ r ih =>
    intro y hy
    let W := fun s z => iteratedFDeriv ℝ r (G s) z
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => E) F).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    have hW : ContDiffOn ℝ ∞ (Function.uncurry W) (Icc a b ×ˢ V) :=
      spatial_iteratedFDeriv_contDiffOn hV hG r
    have hl : (fun z => iteratedFDeriv ℝ r
        (fun y' => iteratedDerivWithin q (fun s => G s y') (Icc a b) t) z) =ᶠ[𝓝 y]
        (fun z => iteratedDerivWithin q (fun s => W s z) (Icc a b) t) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hy) ih
    change L (fderiv ℝ _ y) = iteratedDerivWithin q (fun s => L (fderiv ℝ (W s) y)) (Icc a b) t
    refine (congrArg L (hl.fderiv_eq (𝕜 := ℝ))).trans ?_
    rw [fderiv_iteratedDerivWithin_time_comm hJ hacc hV q ht hy hW]
    have hc := time_slice_smooth (spatialFDeriv_contDiffOn hJ hV hW) hy
    exact (iteratedDerivWithin_clm_comp L ((hc t ht).of_le hq) hJ ht).symm
-- End of space_time_commute


open Bundle DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow

section Metric
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [CompleteSpace E'] [NeZero (Module.finrank ℝ E')] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Time derivatives of a spatial chart derivative. These are the ordinary, fixed-chart,
mixed metric components, with one-sided endpoint derivatives. -/
def chartTimeJet (g : ℝ → SmoothRiemannianMetric I M) (p : M)
    (slots : Fin 2 → Fin (Module.finrank ℝ E')) (J : Set ℝ) (r q : ℕ) (y : E') (t : ℝ) :
    E' [×r]→L[ℝ] ℝ :=
  iteratedDerivWithin q (fun s => iteratedFDeriv ℝ r
    (chartGramOnE (g s) p (slots 0) (slots 1)) y) J t

omit [NeZero (Module.finrank ℝ E')] in
private theorem gram_smooth {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (p : M) (slots : Fin 2 → Fin (Module.finrank ℝ E')) :
    ContDiffOn ℝ ∞ (fun u : ℝ × E' => chartGramOnE (S.base.metric u.1)
      p (slots 0) (slots 1) u.2) (Icc c b ×ˢ (extChartAt I p).target) :=
  chartGramOnE_joint_contDiffOn S.base.metric (Icc c b)
    (solution_metricCLMSection_contMDiffOn_closed S hS hac hcb hcar hreg) p (slots 0) (slots 1)

omit [NeZero (Module.finrank ℝ E')] in
theorem chartTimeJet_hasDerivWithinAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (p : M) (slots : Fin 2 → Fin (Module.finrank ℝ E')) (r q : ℕ)
    {y : E'} (hy : y ∈ (extChartAt I p).target) {t : ℝ} (ht : t ∈ Icc c b) :
    HasDerivWithinAt (chartTimeJet S.base.metric p slots (Icc c b) r q y)
      (chartTimeJet S.base.metric p slots (Icc c b) r (q + 1) y t) (Icc c b) t := by
  let g := fun s v => chartGramOnE (S.base.metric s) p (slots 0) (slots 1) v
  have hsm : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc c b ×ˢ (extChartAt I p).target) :=
    gram_smooth S hS hac hcb hcar hreg p slots
  have hj := spatial_iteratedFDeriv_contDiffOn (isOpen_extChartAt_target (I := I) p) hsm r
  have hc := time_slice_smooth (G := fun s z => iteratedFDeriv ℝ r (g s) z) hj hy
  have hq : (q : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top q)
  unfold chartTimeJet
  rw [iteratedDerivWithin_succ]
  exact (hc.differentiableOn_iteratedDerivWithin hq (uniqueDiffOn_Icc hcb) t ht).hasDerivWithinAt
-- End of chartTimeJet_hasDerivWithinAt

omit [NeZero (Module.finrank ℝ E')] in
theorem chartTimeJet_eq_spatial_time_tensor {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (p : M) (slots : Fin 2 → Fin (Module.finrank ℝ E')) (r q : ℕ)
    {y : E'} (hy : y ∈ (extChartAt I p).target) {t : ℝ} (ht : t ∈ Icc c b) :
    chartTimeJet S.base.metric p slots (Icc c b) r q y t =
      iteratedFDeriv ℝ r (fun z =>
        (iteratedDerivWithin q (fun s => metricTensorField (S.base.metric s)
          ((extChartAt I p).symm z)) (Icc c b) t)
          (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y := by
  have hq : (q : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have he (z : E') :
      (iteratedDerivWithin q (fun s => metricTensorField (S.base.metric s)
        ((extChartAt I p).symm z)) (Icc c b) t)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z)) =
      iteratedDerivWithin q (fun s => chartGramOnE (S.base.metric s) p (slots 0) (slots 1) z)
        (Icc c b) t := by
    let x := (extChartAt I p).symm z
    let v := fun j : Fin 2 => chartBasisVecFiber (I := I) p (slots j) x
    have hs := Perelman.CanonicalNeighborhood.FiniteHorn.metricTensor_contDiffOn_time
      S hS hac hcb hcar hreg x
    exact (iteratedDerivWithin_clm_comp (tensor0SEvalCLM (I := I) v)
      ((hs t ht).of_le hq) (uniqueDiffOn_Icc hcb) ht).symm
  simp_rw [he]
  exact (space_time_commute (G := fun s z => chartGramOnE (S.base.metric s)
    p (slots 0) (slots 1) z) hcb (isOpen_extChartAt_target (I := I) p)
    (gram_smooth S hS hac hcb hcar hreg p slots) r q ht y hy).symm
-- End of chartTimeJet_eq_spatial_time_tensor

end Metric

end RicciFlow.WindowChartTimeJets

end

end

section

/-! # A uniform power rate for all mixed fixed-chart metric derivatives -/

noncomputable section

namespace RicciFlow.WindowPowerTransfer

open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.WindowChartTimeJets
open scoped Topology Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The constant depends on the chart, window, reference metric and prescribed spatial
constants, and is chosen before the sequence of comparison solutions. A common rate β
at every spatial order implies every common mixed rate strictly below β. -/
theorem all_mixed_powers {U : RealTimeInterval} (G : SolutionOn (I := I) (M := M) U)
    (hG : IsSolutionOn G) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hGcar : Icc a b ⊆ U.carrier) (hGreg : Ioo a b ⊆ U.regular)
    (R : SmoothRiemannianMetric I M) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    {β γ : ℝ} (hβ : 0 < β) (hγ : γ < β) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (r q : ℕ) (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℕ → RealTimeInterval}
      (S : (i : ℕ) → SolutionOn (I := I) (M := M) (D i)) (ρ : ℕ → ℝ),
      Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i) →
      (∀ᶠ i in atTop, IsSolutionOn (S i) ∧
        Icc a b ⊆ (D i).carrier ∧ Ioo a b ⊆ (D i).regular) →
      (∀ j, ∀ᶠ i in atTop, ∀ s ∈ Icc c b, ∀ x : M,
        metricDerivNorm j ((S i).base.metric s) (G.base.metric s) R x ≤ A j * ρ i ^ β) →
      ∀ᶠ i in atTop, ∀ s ∈ Icc c b, ∀ y ∈ K,
        ‖chartTimeJet (S i).base.metric p slots (Icc c b) r q y s -
          chartTimeJet G.base.metric p slots (Icc c b) r q y s‖ ≤ C * ρ i ^ γ := by
  let K' : Set M := (extChartAt I p).symm '' K
  have hK' : IsCompact K' :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) p).mono hKt)
  have hKt' : K' ⊆ (chartAt H p).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target (hKt hy)
  obtain ⟨B, hB, hcoord⟩ := chartJet_sub_le R p hK' hKt' r
  let Z := B * ∑ j ∈ Finset.range (r + 1), A j
  have hZ : 0 ≤ Z := mul_nonneg hB (Finset.sum_nonneg fun j _ => hA j)
  obtain ⟨m, _, C, hC, htime⟩ := TimeWindowInterpolation.uniform_time_derivative_rate
    (F := E [×r]→L[ℝ] ℝ) (B := 1) hcb hβ hγ hZ q
  refine ⟨C, hC, ?_⟩
  intro D S ρ hρ hpos hslab hsp
  let V (i : ℕ) (y : K) (k : ℕ) (s : ℝ) :=
    chartTimeJet (S i).base.metric p slots (Icc c b) r k y s -
      chartTimeJet G.base.metric p slots (Icc c b) r k y s
  have hd : ∀ᶠ i in atTop, ∀ (y : K) k s, s ∈ Icc c b →
      HasDerivWithinAt (V i y k) (V i y (k + 1) s) (Icc c b) s := by
    filter_upwards [hslab] with i hi y k s hs
    exact (chartTimeJet_hasDerivWithinAt (S i) hi.1 hac hcb hi.2.1 hi.2.2 p slots r k
      (hKt y.2) hs).sub (chartTimeJet_hasDerivWithinAt G hG hac hcb hGcar hGreg p slots r k
        (hKt y.2) hs)
  have hzero : ∀ᶠ i in atTop, ∀ (y : K) s, s ∈ Icc c b → ‖V i y 0 s‖ ≤ Z * ρ i ^ β := by
    have hall := Filter.eventually_all.mpr (fun k : Fin (r + 1) => hsp k)
    filter_upwards [hall] with i hi y s hs
    let x := (extChartAt I p).symm y
    have hx : x ∈ K' := ⟨y, y.2, rfl⟩
    have hxy : extChartAt I p x = y := (extChartAt I p).right_inv (hKt y.2)
    have hentry := hcoord ((S i).base.metric s) (G.base.metric s) x hx (slots 0) (slots 1)
    rw [hxy] at hentry
    change ‖_ - _‖ ≤ _
    simp only [chartTimeJet, iteratedDerivWithin_zero]
    apply hentry.trans
    calc
      _ ≤ B * ∑ j ∈ Finset.range (r + 1), A j * ρ i ^ β := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact Finset.sum_le_sum fun j hj => hi ⟨j, Finset.mem_range.mp hj⟩ s hs x
      _ = Z * ρ i ^ β := by rw [← Finset.sum_mul, mul_assoc]
  have hspqual (K₁ : Set M) (_ : IsCompact K₁) (k : ℕ) (d : ℝ) (hd' : 0 < d) :
      ∃ N : ℕ, ∀ i ≥ N, ∀ s ∈ Icc c b,
        metricDerivNormSupOn K₁ k ((S i).base.metric s) (G.base.metric s) R < d := by
    apply SpatialToSpacetime.spatial_suprema_of_uniform_orders _ _ R _ k d hd'
    intro j e he
    have hsmall : Tendsto (fun i => A j * ρ i ^ β) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hβ.ne', mul_zero] using
        (((Real.continuous_rpow_const hβ.le).continuousAt (x := 0)).tendsto.comp hρ).const_mul (A j)
    filter_upwards [hsp j, hsmall.eventually_lt_const he] with i hi he' s hs x _
    exact (hi s hs x).trans_lt he'
  obtain ⟨N, hN⟩ := SpatialToSpacetime.mixed_convergence_on_eventual_window S G hG hac hcb
    hslab hGcar hGreg R hspqual p hK hKt r m slots 1 zero_lt_one
  have htop : ∀ᶠ i in atTop, ∀ (y : K) s, s ∈ Icc c b → ‖V i y m s‖ ≤ 1 := by
    filter_upwards [hslab, eventually_ge_atTop N] with i hi hN' y s hs
    dsimp only [V]
    rw [chartTimeJet_eq_spatial_time_tensor (S i) hi.1 hac hcb hi.2.1 hi.2.2 p slots r m
      (hKt y.2) hs, chartTimeJet_eq_spatial_time_tensor G hG hac hcb hGcar hGreg p slots r m
        (hKt y.2) hs]
    exact hN i hN' s hs y y.2
  filter_upwards [htime ρ V hρ hpos hd hzero htop] with i hi s hs y hy
  exact hi ⟨y, hy⟩ s hs
-- End of all_mixed_powers

end RicciFlow.WindowPowerTransfer

end

end

section

/-! # A common power for all fixed-chart mixed derivatives at arbitrary late marks -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open Bundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open _root_.RicciFlow.WindowChartTimeJets
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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
/-- A rate for the actual mixed derivatives on Hamilton's marked parabolic magnifications.
The round metric and the positive exponent are chosen before both derivative orders,
the compact chart box, the time window, and the observing sequence. The constant for
each fixed chart seminorm is independent of the observing times and marks. -/
theorem hamilton_marked_windows_common_spacetime_rate :
    ∃ L : SmoothRiemannianMetric I M, ∃ γ : ℝ, 0 < γ ∧
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ A B : ℝ, ∀ _ : A < B, ∀ _ : B < 3 / 2,
        ∀ (z : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I z).target →
          ∀ (r q : ℕ) (slots : Fin 2 → Fin (Module.finrank ℝ E)),
            ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
              Tendsto t atTop (𝓝[<] T) → ∀ᶠ i in atTop,
                let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
                ∀ s ∈ Icc A B, ∀ y ∈ K,
                  ‖chartTimeJet S.base.metric z slots (Icc A B) r q y s -
                    chartTimeJet (scalarMarkedRoundMetric L) z slots (Icc A B) r q y s‖ ≤
                    C * (T - t i) ^ γ := by
  classical
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; norm_num⟩
  obtain ⟨L, ref, β, hβ, hsec, hsp⟩ := hamilton_marked_windows_common_spatial_rate P hT hM hpos hD
  refine ⟨L, β / 2, half_pos hβ, hsec, ?_⟩
  intro A B hAB hB z K hK hKt r q slots
  choose Csp hCsp hpower using hsp A B hB
  have ha : A - 1 < 3 / 2 := by linarith only [hAB, hB]
  let G := scalarMarkedRoundSolution L (A - 1) ha
  have hG := scalarMarkedRoundSolution_isSolutionOn hM L hsec ha
  obtain ⟨C, hC, hmix⟩ := _root_.RicciFlow.WindowPowerTransfer.all_mixed_powers G hG
    (sub_lt_self A zero_lt_one) hAB (fun s (hs : s ∈ Icc (A - 1) B) => ⟨hs.1, hs.2.trans_lt hB⟩)
    (fun s (hs : s ∈ Ioo (A - 1) B) => ⟨hs.1, hs.2.trans hB⟩)
    ref Csp hCsp hβ (half_lt_self hβ) z hK hKt r q slots
  refine ⟨C, hC, ?_⟩
  intro t p hp ht
  obtain ⟨_, _, _, hsol⟩ := hamilton_marked_window_solution_data P hT hM hpos hD
  have hslab := (hsol t p hp ht A B hAB hB).2.1
  let S := fun i => markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
  have hρ : Tendsto (fun i => T - t i) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := T)).sub (ht.mono_right nhdsWithin_le_nhds)
  apply hmix S (fun i => T - t i) hρ _ hslab (fun j => hpower j t p hp ht)
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
  exact sub_pos.mpr hi
-- End of hamilton_marked_windows_common_spacetime_rate

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

section

/-! # Differential polynomials in the entries of the metric and its inverse -/

noncomputable section

namespace RicciFlow.CoordinateJetPolynomials

/-- The leaves are inverse matrix entries and (possibly differentiated) metric entries.
The first index in the derivative word acts last on the function. -/
inductive Expr (n : ℕ)
  | const (c : ℝ)
  | inverse (i j : Fin n)
  | metric (dirs : List (Fin n)) (i j : Fin n)
  | add (u v : Expr n)
  | mul (u v : Expr n)

namespace Expr
variable {n : ℕ}

def eval (a : Fin n → Fin n → ℝ) (g : List (Fin n) → Fin n → Fin n → ℝ) : Expr n → ℝ
  | .const c => c
  | .inverse i j => a i j
  | .metric dirs i j => g dirs i j
  | .add u v => u.eval a g + v.eval a g
  | .mul u v => u.eval a g * v.eval a g

/-- Highest number of spatial derivatives of an input metric entry. -/
def order : Expr n → ℕ
  | .const _ | .inverse _ _ => 0
  | .metric dirs _ _ => dirs.length
  | .add u v | .mul u v => max u.order v.order

def sub (u v : Expr n) : Expr n := .add u (.mul (.const (-1)) v)

def sum : (m : ℕ) → (Fin m → Expr n) → Expr n
  | 0, _ => .const 0
  | m + 1, f => .add (f 0) (sum m (fun i => f i.succ))

@[simp] theorem eval_sum (a g) (m : ℕ) (f : Fin m → Expr n) :
    (sum m f).eval a g = ∑ i, (f i).eval a g := by
  induction m with
  | zero => simp [sum, eval]
  | succ m ih => rw [sum, eval, ih, Fin.sum_univ_succ]

private theorem order_sum {k : ℕ} (m : ℕ) (f : Fin m → Expr n) (h : ∀ i, (f i).order ≤ k) :
    (sum m f).order ≤ k := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact max_le (h 0) (ih _ fun i => h i.succ)

def inverseVariation (a b : Fin n) (v : Fin n → Fin n → Expr n) : Expr n :=
  .mul (.const (-1)) (sum n fun l => sum n fun m =>
    .mul (.mul (.inverse a l) (v l m)) (.inverse m b))

private theorem order_inverseVariation {k : ℕ} (a b : Fin n) (v : Fin n → Fin n → Expr n)
    (h : ∀ l m, (v l m).order ≤ k) : (inverseVariation a b v).order ≤ k := by
  apply max_le (Nat.zero_le _)
  exact order_sum _ _ fun l => order_sum _ _ fun m => max_le (max_le (Nat.zero_le _) (h l m))
    (Nat.zero_le _)

/-- Ordinary spatial differentiation in a fixed chart direction. -/
def space (d : Fin n) : Expr n → Expr n
  | .const _ => .const 0
  | .inverse i j => inverseVariation i j (.metric [d])
  | .metric dirs i j => .metric (d :: dirs) i j
  | .add u v => .add (space d u) (space d v)
  | .mul u v => .add (.mul (space d u) v) (.mul u (space d v))

theorem order_space (d : Fin n) (u : Expr n) : (u.space d).order ≤ u.order + 1 := by
  induction u with
  | const => exact Nat.zero_le _
  | inverse i j => exact order_inverseVariation i j _ (fun _ _ => le_rfl)
  | metric => exact le_rfl
  | add u v hu hv => simp only [space, order] at *; omega
  | mul u v hu hv => simp only [space, order] at *; omega

def spaceList : List (Fin n) → Expr n → Expr n
  | [], u => u
  | h :: t, u => (spaceList t u).space h

theorem order_spaceList (dirs : List (Fin n)) (u : Expr n) :
    (spaceList dirs u).order ≤ u.order + dirs.length := by
  induction dirs with
  | nil => simp [spaceList]
  | cons h t ih => simpa only [spaceList, List.length_cons, Nat.add_assoc] using
      (order_space h (spaceList t u)).trans (Nat.add_le_add_right ih 1)

def christoffel (i j k : Fin n) : Expr n :=
  .mul (.const (1/2)) (sum n fun l => .mul (.inverse k l)
    ((.add (.metric [i] l j) (.metric [j] l i) : Expr n).sub (.metric [l] i j)))

private theorem order_christoffel (i j k : Fin n) : (christoffel i j k).order ≤ 1 := by
  apply max_le (Nat.zero_le _)
  exact order_sum _ _ (fun _ => by rfl)

/-- The coordinate expression for minus twice Ricci. -/
def velocity (i k : Fin n) : Expr n :=
  .mul (.const (-2)) (sum n fun j => .add
    (((christoffel i k j).space j).sub ((christoffel i j j).space k))
    (sum n fun m => (.mul (christoffel j m j) (christoffel i k m) : Expr n).sub
      (.mul (christoffel k m j) (christoffel i j m))))

private theorem order_sub {k : ℕ} {u v : Expr n} (hu : u.order ≤ k) (hv : v.order ≤ k) :
    (u.sub v).order ≤ k := max_le hu (max_le (Nat.zero_le _) hv)

theorem order_velocity (i k : Fin n) : (velocity i k).order ≤ 2 := by
  apply max_le (Nat.zero_le _)
  apply order_sum
  intro j
  apply max_le
  · exact order_sub ((order_space ..).trans (Nat.add_le_add_right (order_christoffel ..) 1))
      ((order_space ..).trans (Nat.add_le_add_right (order_christoffel ..) 1))
  · apply order_sum
    intro m
    exact order_sub (max_le ((order_christoffel ..).trans (by decide))
      ((order_christoffel ..).trans (by decide))) (max_le
      ((order_christoffel ..).trans (by decide)) ((order_christoffel ..).trans (by decide)))

/-- The Ricci equation determines one more time derivative by the ordinary product rule. -/
def time : Expr n → Expr n
  | .const _ => .const 0
  | .inverse i j => inverseVariation i j velocity
  | .metric dirs i j => spaceList dirs (velocity i j)
  | .add u v => .add u.time v.time
  | .mul u v => .add (.mul u.time v) (.mul u v.time)

theorem order_time (u : Expr n) : u.time.order ≤ u.order + 2 := by
  induction u with
  | const => exact Nat.zero_le _
  | inverse i j => exact order_inverseVariation i j _ order_velocity
  | metric dirs i j =>
    have h := order_spaceList dirs (velocity i j)
    have h' := order_velocity i j
    change (spaceList dirs (velocity i j)).order ≤ dirs.length + 2
    omega
  | add u v hu hv => simp only [time, order] at *; omega
  | mul u v hu hv => simp only [time, order] at *; omega

def mixed (dirs : List (Fin n)) (q : ℕ) (i j : Fin n) : Expr n :=
  spaceList dirs (time^[q] (.metric [] i j))

theorem order_mixed (dirs : List (Fin n)) (q : ℕ) (i j : Fin n) :
    (mixed dirs q i j).order ≤ dirs.length + 2 * q := by
  have h (k : ℕ) : (time^[k] (.metric [] i j : Expr n)).order ≤ 2 * k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have ht := order_time (time^[k] (.metric [] i j : Expr n))
      omega
  have hs := order_spaceList dirs (time^[q] (.metric [] i j : Expr n))
  change _ ≤ dirs.length + 2 * q
  exact hs.trans (by simpa only [Nat.add_comm] using Nat.add_le_add_right (h q) dirs.length)
-- End of order_mixed

/-- The constant depends on the differential polynomial and the common bound on its
inputs. Only metric derivatives through the order occurring in that polynomial enter. -/
theorem error_bound (u : Expr n) (B : ℝ) (hB : 0 ≤ B) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (a a' : Fin n → Fin n → ℝ)
      (g g' : List (Fin n) → Fin n → Fin n → ℝ) (e : ℝ), 0 ≤ e →
      (∀ i j, |a i j| ≤ B ∧ |a' i j| ≤ B ∧ |a i j - a' i j| ≤ e) →
      (∀ d, d.length ≤ u.order → ∀ i j,
        |g d i j| ≤ B ∧ |g' d i j| ≤ B ∧ |g d i j - g' d i j| ≤ e) →
      |u.eval a g| ≤ A ∧ |u.eval a' g'| ≤ A ∧ |u.eval a g - u.eval a' g'| ≤ C * e := by
  induction u with
  | const c =>
    refine ⟨|c|, 0, abs_nonneg _, le_rfl, ?_⟩
    simp [eval]
  | inverse i j =>
    refine ⟨B, 1, hB, zero_le_one, ?_⟩
    intro a a' g g' e _ h _
    simpa only [eval, one_mul] using h i j
  | metric d i j =>
    refine ⟨B, 1, hB, zero_le_one, ?_⟩
    intro a a' g g' e _ _ h
    simpa only [eval, one_mul] using h d le_rfl i j
  | add u v hu hv =>
    obtain ⟨A,C,hA,hC,hu⟩ := hu
    obtain ⟨D,L,hD,hL,hv⟩ := hv
    refine ⟨A + D,C + L,add_nonneg hA hD,add_nonneg hC hL,?_⟩
    intro a a' g g' e he hi hg
    obtain ⟨h₁,h₂,h₃⟩ := hu a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_left ..)))
    obtain ⟨h₄,h₅,h₆⟩ := hv a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_right ..)))
    simp only [eval, add_sub_add_comm (u.eval a g) _ (u.eval a' g'), add_mul]
    exact ⟨(abs_add_le ..).trans (add_le_add h₁ h₄), (abs_add_le ..).trans (add_le_add h₂ h₅),
      (abs_add_le ..).trans (add_le_add h₃ h₆)⟩
  | mul u v hu hv =>
    obtain ⟨A,C,hA,hC,hu⟩ := hu
    obtain ⟨D,L,hD,hL,hv⟩ := hv
    refine ⟨A * D,A * L + C * D,mul_nonneg hA hD,
      add_nonneg (mul_nonneg hA hL) (mul_nonneg hC hD),?_⟩
    intro a a' g g' e he hi hg
    obtain ⟨h₁,h₂,h₃⟩ := hu a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_left ..)))
    obtain ⟨h₄,h₅,h₆⟩ := hv a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_right ..)))
    simp only [eval, abs_mul]
    refine ⟨mul_le_mul h₁ h₄ (abs_nonneg _) hA, mul_le_mul h₂ h₅ (abs_nonneg _) hA, ?_⟩
    calc
      _ = |u.eval a g * (v.eval a g - v.eval a' g') +
            (u.eval a g - u.eval a' g') * v.eval a' g'| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by
        rw [abs_mul, abs_mul]
        have hz := add_le_add (mul_le_mul h₁ h₆ (abs_nonneg _) hA)
          (mul_le_mul h₃ h₅ (abs_nonneg _) (mul_nonneg hC he))
        linarith only [hz, show A * (L * e) + C * e * D = (A * L + C * D) * e by ring])
-- End of error_bound

end Expr
end RicciFlow.CoordinateJetPolynomials

end

end

section

/-! # Evaluation of coordinate differential polynomials on Riemannian metrics -/

noncomputable section

namespace RicciFlow.CoordinateJetPolynomials

open DifferentialGeometry Filter Set
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate derivatives of a scalar, in the order specified by the list. -/
def word : List (Fin (Module.finrank ℝ E)) → (E → ℝ) → E → ℝ
  | [], f => f
  | d :: rest, f => partialDeriv d (word rest f)

theorem word_smooth {V : Set E} (hV : IsOpen V) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (dirs : List (Fin (Module.finrank ℝ E))) : ContDiffOn ℝ ∞ (word dirs f) V := by
  induction dirs with
  | nil => exact hf
  | cons d _ ih => exact partialDeriv_contDiffOn_of_isOpen hV ih d

theorem word_congr {V : Set E} (hV : IsOpen V) {f g : E → ℝ} (h : EqOn f g V)
    (dirs : List (Fin (Module.finrank ℝ E))) : EqOn (word dirs f) (word dirs g) V := by
  induction dirs with
  | nil => exact h
  | cons d _ ih =>
    intro y hy
    exact congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E d))
      ((eventuallyEq_of_mem (hV.mem_nhds hy) ih).fderiv_eq)

section Chart
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def onMetric (g : SmoothRiemannianMetric I M) (p : M) (u : Expr (Module.finrank ℝ E))
    (y : E) : ℝ :=
  u.eval (fun i j => chartInvGramOnE g p i j y) (fun dirs i j => word dirs (chartGramOnE g p i j) y)

private theorem metricExpr_smooth (g : SmoothRiemannianMetric I M) (p : M)
    {V : Set E} (ho : IsOpen V) (hV : V ⊆ (extChartAt I p).target)
    (u : Expr (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (onMetric g p u) V := by
  induction u with
  | const => exact contDiffOn_const
  | inverse i j => exact (chartInvGramOnE_contDiffOn g p i j).mono hV
  | metric dirs i j => exact word_smooth ho ((chartGramOnE_contDiffOn g p i j).mono hV) dirs
  | add _ _ hu hv => exact hu.add hv
  | mul _ _ hu hv => exact hu.mul hv

theorem eval_space (g : SmoothRiemannianMetric I M) (p : M) (d : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I p).target) (u : Expr (Module.finrank ℝ E)) :
    onMetric g p (u.space d) y = partialDeriv d (onMetric g p u) y := by
  have hf (P : Expr (Module.finrank ℝ E)) : DifferentiableAt ℝ (onMetric g p P) y :=
    ((metricExpr_smooth g p isOpen_interior interior_subset P).contDiffAt
      (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  induction u with
  | const c =>
    change 0 = (fderiv ℝ (fun _ : E => c) y) _
    simp
  | inverse i j =>
    change _ = partialDeriv d (chartInvGramOnE g p i j) y
    rw [partialDeriv_chartInvGramOnE_eq g p y d i j hy]
    simp only [onMetric, Expr.space, Expr.inverseVariation, Expr.eval, Expr.eval_sum, word,
      neg_one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  | metric dirs i j => rfl
  | add u v hu hv =>
    change onMetric g p (u.space d) y + onMetric g p (v.space d) y =
      (fderiv ℝ (fun z => onMetric g p u z + onMetric g p v z) y) _
    rw [hu, hv, fderiv_fun_add (hf u) (hf v)]
    rfl
  | mul u v hu hv =>
    change onMetric g p (u.space d) y * onMetric g p v y +
      onMetric g p u y * onMetric g p (v.space d) y =
      (fderiv ℝ (fun z => onMetric g p u z * onMetric g p v z) y) _
    rw [hu, hv, fderiv_fun_mul (hf u) (hf v)]
    simp only [partialDeriv, add_apply, smul_apply,
      smul_eq_mul]
    ring

theorem eval_spaceList (g : SmoothRiemannianMetric I M) (p : M)
    (dirs : List (Fin (Module.finrank ℝ E))) (u : Expr (Module.finrank ℝ E)) :
    EqOn (onMetric g p (Expr.spaceList dirs u)) (word dirs (onMetric g p u))
      (interior (extChartAt I p).target) := by
  induction dirs with
  | nil => exact fun _ _ => rfl
  | cons d t ih =>
    intro y hy
    rw [Expr.spaceList, eval_space g p d hy]
    exact word_congr isOpen_interior ih [d] hy

private theorem eval_christoffel (g : SmoothRiemannianMetric I M) (p : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    onMetric g p (Expr.christoffel i j k) = chartChristoffel g p i j k := by
  funext y
  simp only [onMetric, Expr.christoffel, Expr.eval, Expr.eval_sum, Expr.sub, word,
    chartChristoffel_def, neg_one_mul, ← sub_eq_add_neg]
  rfl

theorem eval_velocity (g : SmoothRiemannianMetric I M) (p : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ interior (extChartAt I p).target) :
    onMetric g p (Expr.velocity i j) y = -2 * chartRicciTensor g p i j y := by
  simp only [onMetric, Expr.velocity, Expr.eval, Expr.eval_sum, Expr.sub, neg_one_mul,
    ← sub_eq_add_neg, chartRicciTensor_def, chartRiemannTensor_def]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change (onMetric g p ((Expr.christoffel i j k).space k) y -
    onMetric g p ((Expr.christoffel i k k).space j) y) + _ = _
  simp_rw [eval_space g p _ hy, eval_christoffel]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  change onMetric g p (Expr.christoffel k l k) y * onMetric g p (Expr.christoffel i j l) y -
    onMetric g p (Expr.christoffel j l k) y * onMetric g p (Expr.christoffel i k l) y = _
  simp only [eval_christoffel]
-- End of eval_velocity

end Chart
end RicciFlow.CoordinateJetPolynomials

end

end

section

/-! # Exact, finite-order transfer from a spatial metric difference to mixed derivatives -/

noncomputable section

namespace RicciFlow.CoordinateJetPolynomials

open DifferentialGeometry Filter Set Bundle
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem word_joint {J : Set ℝ} {V : Set E} (hV : IsOpen V)
    {G : ℝ → E → ℝ} (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V))
    (dirs : List (Fin (Module.finrank ℝ E))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => word dirs (G z.1) z.2) (J ×ˢ V) := by
  induction dirs with
  | nil => exact hG
  | cons d t ih =>
    exact (ih.fderiv_snd (G := fun s y => word t (G s) y) hV (m := ∞) (by simp)).clm_apply
      contDiffOn_const

private theorem word_commutes {a b : ℝ} (hab : a < b) {V : Set E} (hV : IsOpen V)
    {G : ℝ → E → ℝ} (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ V))
    (dirs : List (Fin (Module.finrank ℝ E))) (q : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ y ∈ V, word dirs (fun z => iteratedDerivWithin q (fun s => G s z) (Icc a b) t) y =
      iteratedDerivWithin q (fun s => word dirs (G s) y) (Icc a b) t := by
  induction dirs with
  | nil => exact fun _ _ => rfl
  | cons d h ih =>
    intro y hy
    let J := Icc a b
    let W := fun s z => word h (G s) z
    let L := ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E d)
    have hJ := uniqueDiffOn_Icc hab
    have hacc : J ⊆ closure (interior J) := by
      rw [show J = Icc a b from rfl, interior_Icc, closure_Ioo hab.ne]
    have hW : ContDiffOn ℝ ∞ (Function.uncurry W) (J ×ˢ V) := word_joint hV hG h
    have hc := hW.fderiv_snd hV (m := ∞) (by simp)
    have hs : ContDiffOn ℝ ∞ (fun s => fderiv ℝ (W s) y) J :=
      hc.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht' => ⟨ht', hy⟩)
    have eq := (eventuallyEq_of_mem (hV.mem_nhds hy) ih).fderiv_eq (𝕜 := ℝ)
    change L (fderiv ℝ _ y) = iteratedDerivWithin q (fun s => L (fderiv ℝ (W s) y)) J t
    rw [eq, fderiv_iteratedDerivWithin_time_comm hJ hacc hV q ht hy hW]
    exact (iteratedDerivWithin_clm_comp L ((hs t ht).of_le
      (show (q : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) hJ ht).symm

section Geometry
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {D : RealTimeInterval}

private theorem chart_velocity (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (p : M) {y : F} (hy : y ∈ (extChartAt I p).target)
    (i j : Fin (Module.finrank ℝ F)) :
    HasDerivAt (fun s => chartGramOnE (S.base.metric s) p i j y)
      (onMetric (S.base.metric t) p (Expr.velocity i j) y) t := by
  rw [eval_velocity _ _ _ _ ((isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hy)]
  have hbase : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I p).map_target hy
  have hh := metricDerivAt S hS ⟨t, ht⟩ ((extChartAt I p).symm y)
    (chartBasisVecFiber (I := I) p i _) (chartBasisVecFiber (I := I) p j _)
  change HasDerivAt (fun s => chartGramOnE (S.base.metric s) p i j y)
    (-2 * metricRicciAt (I := I) (S.base.metric t) ((extChartAt I p).symm y)
      (vec2 (chartBasisVecFiber (I := I) p i _) (chartBasisVecFiber (I := I) p j _))) t at hh
  rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_chartBasisVec_alpha_eq _ p i j hbase,
    (extChartAt I p).right_inv hy] at hh
  exact hh

private theorem chart_inverse_velocity (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (p : M) {y : F}
    (hy : y ∈ (extChartAt I p).target) (i j : Fin (Module.finrank ℝ F)) :
    HasDerivAt (fun s => chartInvGramOnE (S.base.metric s) p i j y)
      (onMetric (S.base.metric t) p (Expr.inverseVariation i j Expr.velocity) y) t := by
  let x := (extChartAt I p).symm y
  have hx := extChartAt_symm_mem_trivializationAt_baseSet (I := I) p hy
  let b := chartBasisFamily (I := I) p hx
  let v := fun a l => onMetric (S.base.metric t) p (Expr.velocity a l) y
  have hd (a l) : HasDerivAt (fun s => (S.base.metric s).inner x (b a) (b l)) (v a l) t := by
    simpa only [b, chartBasisFamily_apply, x, v, chartGramOnE_def, chartGramMatrix_apply] using
      chart_velocity S hS ht p hy a l
  have hh := hasDerivAt_basisInvMetric S.base.metric v b hd i j
  have he (s a l) : basisInvMetric (I := I) (S.base.metric s) x b a l =
      chartInvGramOnE (S.base.metric s) p a l y := by
    have he' := congrFun (curvatureJetPolynomialValues_eq_chart S 0 s p hx) (Sum.inl (a,l))
    exact he'
  change HasDerivAt (fun s => basisInvMetric (I := I) (S.base.metric s) x b i j)
    (-(∑ a, ∑ l, basisInvMetric (I := I) (S.base.metric t) x b i a * v a l *
      basisInvMetric (I := I) (S.base.metric t) x b l j)) t at hh
  simp only [he] at hh
  simpa only [onMetric, Expr.inverseVariation, Expr.eval, Expr.eval_sum, neg_one_mul, v] using hh

private theorem hasDerivWithin_word_velocity (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b) (hr : Icc a b ⊆ D.regular) (p : M)
    (dirs : List (Fin (Module.finrank ℝ F))) (i j : Fin (Module.finrank ℝ F))
    {t : ℝ} (ht : t ∈ Icc a b) {y : F} (hy : y ∈ (extChartAt I p).target) :
    HasDerivWithinAt (fun s => word dirs (chartGramOnE (S.base.metric s) p i j) y)
      (onMetric (S.base.metric t) p (Expr.spaceList dirs (Expr.velocity i j)) y) (Icc a b) t := by
  let V := (extChartAt I p).target
  let G := fun s => chartGramOnE (S.base.metric s) p i j
  have ho : IsOpen V := isOpen_extChartAt_target p
  have hg : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ V) :=
    chartGramOnE_joint_contDiffOn S.base.metric _ (hS.smoothMetric.metricCLMSection_contMDiffOn hr)
      p i j
  have hw := word_joint ho hg dirs
  have hsm : ContDiffOn ℝ ∞ (fun s => word dirs (G s) y) (Icc a b) :=
    hw.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs, hy⟩)
  have hdiff := (hsm.differentiableOn (by simp)) t ht
  convert hdiff.hasDerivWithinAt using 1
  rw [← iteratedDerivWithin_one, ← word_commutes hab ho hg dirs 1 ht y hy]
  have he := eval_spaceList (S.base.metric t) p dirs (Expr.velocity i j)
    ((ho.interior_eq.symm ▸ hy) : y ∈ interior V)
  refine he.trans (word_congr ho ?_ dirs hy)
  intro z hz
  change _ = iteratedDerivWithin 1 (fun s => G s z) _ t
  rw [iteratedDerivWithin_one]
  exact ((chart_velocity S hS (hr ht) p hz i j).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t ht)).symm

theorem onMetric_time (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hr : Icc a b ⊆ D.regular) (p : M)
    {t : ℝ} (ht : t ∈ Icc a b) {y : F} (hy : y ∈ (extChartAt I p).target)
    (u : Expr (Module.finrank ℝ F)) :
    HasDerivWithinAt (fun s => onMetric (S.base.metric s) p u y)
      (onMetric (S.base.metric t) p u.time y) (Icc a b) t := by
  induction u with
  | const c => exact hasDerivWithinAt_const t _ c
  | inverse i j => exact (chart_inverse_velocity S hS (hr ht) p hy i j).hasDerivWithinAt
  | metric dirs i j => exact hasDerivWithin_word_velocity S hS hab hr p dirs i j ht hy
  | add U V hU hV => exact hU.fun_add hV
  | mul U V hU hV => exact hU.fun_mul hV

/-- Each mixed derivative in a fixed coordinate chart is the indicated polynomial of
the inverse metric and ordinary spatial derivatives of the metric on its regular window. -/
theorem mixed_metric_polynomial (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hr : Icc a b ⊆ D.regular) (p : M)
    (dirs : List (Fin (Module.finrank ℝ F))) (q : ℕ) (i j : Fin (Module.finrank ℝ F))
    {t : ℝ} (ht : t ∈ Icc a b) {y : F} (hy : y ∈ (extChartAt I p).target) :
    word dirs (fun z => iteratedDerivWithin q
      (fun s => chartGramOnE (S.base.metric s) p i j z) (Icc a b) t) y =
      onMetric (S.base.metric t) p (Expr.mixed dirs q i j) y := by
  have h (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (z : F) (hz : z ∈ (extChartAt I p).target) :
      iteratedDerivWithin k (fun u => chartGramOnE (S.base.metric u) p i j z) (Icc a b) s =
        onMetric (S.base.metric s) p (Expr.time^[k] (.metric [] i j)) z := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDerivWithin_succ, Function.iterate_succ_apply']
      exact ((onMetric_time S hS hab hr p hs hz (Expr.time^[k] (.metric [] i j))).congr
        (fun v hv => ih v hv) (ih s hs)).derivWithin (uniqueDiffOn_Icc hab s hs)
  have ho := isOpen_extChartAt_target (I := I) p
  exact (word_congr ho (fun z hz => h q t ht z hz) dirs hy).trans
    (eval_spaceList _ _ _ _ (ho.interior_eq.symm ▸ hy)).symm
-- End of mixed_metric_polynomial

private theorem abs_sum_fin_le {n : ℕ} (f : Fin n → ℝ) {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ n * c := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- On any two genuine regular Ricci flows, a bound e on spatial metric component
differences through r+2q gives C e on this fixed-coordinate mixed metric derivative.
Upper bounds on both inverse matrices and those metric derivatives determine C.
There is no time derivative or inverse difference assumption. -/
theorem mixed_coordinate_error_bound
    (dirs : List (Fin (Module.finrank ℝ F))) (q : ℕ) (i j : Fin (Module.finrank ℝ F))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D₁ D₂ : RealTimeInterval}
      (S : SolutionOn (I := I) (M := M) D₁) (U : SolutionOn (I := I) (M := M) D₂),
      IsSolutionOn S → IsSolutionOn U → ∀ {a b : ℝ}, a < b →
      Icc a b ⊆ D₁.regular → Icc a b ⊆ D₂.regular → ∀ (p : M) {y : F},
      y ∈ (extChartAt I p).target → ∀ {t : ℝ}, t ∈ Icc a b → ∀ (e : ℝ), 0 ≤ e →
      let g := S.base.metric t
      let h := U.base.metric t
      (∀ l m, |chartInvGramOnE g p l m y| ≤ B ∧ |chartInvGramOnE h p l m y| ≤ B) →
      (∀ d : List (Fin (Module.finrank ℝ F)), d.length ≤ dirs.length + 2*q → ∀ l m,
        |word d (chartGramOnE g p l m) y| ≤ B ∧ |word d (chartGramOnE h p l m) y| ≤ B ∧
        |word d (chartGramOnE g p l m) y - word d (chartGramOnE h p l m) y| ≤ e) →
      |word dirs (fun z => iteratedDerivWithin q
          (fun s => chartGramOnE (S.base.metric s) p i j z) (Icc a b) t) y -
        word dirs (fun z => iteratedDerivWithin q
          (fun s => chartGramOnE (U.base.metric s) p i j z) (Icc a b) t) y| ≤ C * e := by
  let n := Module.finrank ℝ F
  let k : ℝ := n * (n * (B * B))
  let d := max 1 k
  have hd : 0 ≤ d := zero_le_one.trans (le_max_left ..)
  obtain ⟨_, C, _, hC, hP⟩ := (Expr.mixed dirs q i j).error_bound B hB
  refine ⟨C * d, mul_nonneg hC hd, ?_⟩
  intro D₁ D₂ S U hS hU a b hab hr₁ hr₂ p y hy t ht e he
  dsimp only
  intro hi hg
  rw [mixed_metric_polynomial S hS hab hr₁, mixed_metric_polynomial U hU hab hr₂] <;>
    try assumption
  let g := S.base.metric t
  let h := U.base.metric t
  have he' : e ≤ d * e := le_mul_of_one_le_left he (le_max_left ..)
  have hi' (l m : Fin n) :
      |chartInvGramOnE g p l m y - chartInvGramOnE h p l m y| ≤ d * e := by
    rw [Spectral.DeTurckCoefficients.invGramOnE_sub_eq g h p l m
      ((isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hy)]
    have hbound (v w : Fin n) :
        |chartInvGramOnE g p l w y * (chartGramOnE h p w v y - chartGramOnE g p w v y) *
          chartInvGramOnE h p v m y| ≤ B * e * B := by
      rw [abs_mul, abs_mul, abs_sub_comm (chartGramOnE h p w v y)]
      apply mul_le_mul _ (hi v m).2 (abs_nonneg _) (mul_nonneg hB he)
      exact mul_le_mul (hi l w).1 (hg [] (Nat.zero_le _) w v).2.2 (abs_nonneg _) hB
    calc
      _ ≤ (n : ℝ) * (n * (B * e * B)) :=
        abs_sum_fin_le _ (fun v => abs_sum_fin_le _ (hbound v))
      _ = k * e := by dsimp [k]; ring
      _ ≤ d * e := mul_le_mul_of_nonneg_right (le_max_right ..) he
  have hresult := hP (fun l m => chartInvGramOnE g p l m y)
    (fun l m => chartInvGramOnE h p l m y)
    (fun w l m => word w (chartGramOnE g p l m) y)
    (fun w l m => word w (chartGramOnE h p l m) y) (d*e) (mul_nonneg hd he)
    (fun l m => ⟨(hi l m).1, (hi l m).2, hi' l m⟩)
    (fun w hw l m => by
      obtain ⟨h₁,h₂,h₃⟩ := hg w (hw.trans (Expr.order_mixed ..)) l m
      exact ⟨h₁,h₂,h₃.trans he'⟩)
  simpa only [onMetric, g, h, mul_assoc] using hresult.2.2
-- End of mixed_coordinate_error_bound

end Geometry
end RicciFlow.CoordinateJetPolynomials

end

end

section

/-! # Metric derivatives in coordinate directions and the inverse of a nearby matrix -/

noncomputable section
namespace RicciFlow.CoordinateJetPolynomials

open DifferentialGeometry Filter Set
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def dirFactor : List (Fin (Module.finrank ℝ E)) → ℝ
  | [] => 1
  | d :: ds => ‖chartModelBasis E d‖ * dirFactor ds

theorem dirFactor_nonneg (ds : List (Fin (Module.finrank ℝ E))) : 0 ≤ dirFactor ds := by
  induction ds with
  | nil => exact zero_le_one
  | cons d _ ih => exact mul_nonneg (norm_nonneg _) ih

private theorem word_norm_le {V : Set E} (ho : IsOpen V) {y : E} (hy : y ∈ V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (ds : List (Fin (Module.finrank ℝ E))) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (word ds f) V y‖ ≤
      dirFactor ds * ‖iteratedFDerivWithin ℝ (k + ds.length) f V y‖ := by
  induction ds generalizing k with
  | nil => simp [word, dirFactor]
  | cons d ds ih =>
    have h := norm_iteratedFDerivWithin_partialDeriv_le ho (word_smooth ho hf ds) d k hy
    apply h.trans
    have hz := mul_le_mul_of_nonneg_left (ih (k+1)) (norm_nonneg (chartModelBasis E d))
    rw [show (k+1)+ds.length = k+(ds.length+1) by omega] at hz
    simpa only [dirFactor, List.length_cons, mul_assoc] using hz

private theorem word_sub {V : Set E} (ho : IsOpen V) {f g : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) (ds : List (Fin (Module.finrank ℝ E))) :
    EqOn (word ds (fun z => f z - g z)) (fun z => word ds f z - word ds g z) V := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro y hy
    exact (word_congr ho ih [d] hy).trans
      ((partialDeriv_sub_eqOn ho (word_smooth ho hf ds) (word_smooth ho hg ds) d hy).symm)

theorem word_difference_bound {V : Set E} (ho : IsOpen V) {y : E} (hy : y ∈ V)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (ds : List (Fin (Module.finrank ℝ E))) :
    |word ds f y - word ds g y| ≤ dirFactor ds *
      ‖iteratedFDeriv ℝ ds.length f y - iteratedFDeriv ℝ ds.length g y‖ := by
  have hh := word_norm_le ho hy (hf.sub hg) ds 0
  rw [norm_iteratedFDerivWithin_zero, zero_add, iteratedFDerivWithin_of_isOpen _ ho hy] at hh
  have hle : (ds.length : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  change ‖word ds (fun x => f x - g x) y‖ ≤
    dirFactor ds * ‖iteratedFDeriv ℝ ds.length (f-g) y‖ at hh
  rw [iteratedFDeriv_sub_apply ((hf.contDiffAt (ho.mem_nhds hy)).of_le hle)
    ((hg.contDiffAt (ho.mem_nhds hy)).of_le hle)] at hh
  have hx := word_sub ho hf hg ds hy
  dsimp only at hx
  rw [← hx]
  exact hh

theorem word_bound {V : Set E} (ho : IsOpen V) {y : E} (hy : y ∈ V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (ds : List (Fin (Module.finrank ℝ E))) :
    |word ds f y| ≤ dirFactor ds * ‖iteratedFDeriv ℝ ds.length f y‖ := by
  have hh := word_norm_le ho hy hf ds 0
  rw [norm_iteratedFDerivWithin_zero, zero_add, iteratedFDerivWithin_of_isOpen _ ho hy] at hh
  exact hh

theorem exists_dirFactor_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ds : List (Fin (Module.finrank ℝ E)), ds.length ≤ k → dirFactor ds ≤ C := by
  let c := 1 + ∑ i, ‖chartModelBasis E i‖
  have hc : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have h (i : Fin (Module.finrank ℝ E)) : ‖chartModelBasis E i‖ ≤ c := by
    have hsum := Finset.single_le_sum (f := fun j => ‖chartModelBasis E j‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp only [c]
    linarith
  have hpow (ds : List (Fin (Module.finrank ℝ E))) : dirFactor ds ≤ c^ds.length := by
    induction ds with
    | nil => simp [dirFactor]
    | cons d ds ih =>
      rw [dirFactor, List.length_cons, pow_succ, mul_comm (c^ds.length) c]
      exact mul_le_mul (h d) ih (dirFactor_nonneg _) (zero_le_one.trans hc)
  exact ⟨c^k, pow_pos (zero_lt_one.trans_le hc) _, fun ds hd => (hpow ds).trans
    (pow_le_pow_right₀ hc hd)⟩

private theorem abs_sum {n : ℕ} (f : Fin n → ℝ) {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ n * c := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

variable [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A uniform inverse bound for the target also bounds the inverse of any sufficiently
close positive definite metric. Only the ordinary zeroth-order component error is used. -/
theorem nearby_inverse_bound (B : ℝ) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g h : SmoothRiemannianMetric I M) (p : M) (y : E),
      y ∈ interior (extChartAt I p).target →
      (∀ i j, |chartInvGramOnE h p i j y| ≤ B) →
      (∀ i j, |chartGramOnE g p i j y - chartGramOnE h p i j y| ≤ δ) →
      ∀ i j, |chartInvGramOnE g p i j y| ≤ 2 * B := by
  classical
  let n := Module.finrank ℝ E
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  let δ := (2 * (n : ℝ) ^ 2 * B)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro g h p y hy hh hdiff
  let entry := fun ij : Fin n × Fin n => |chartInvGramOnE g p ij.1 ij.2 y|
  let L := Finset.univ.sup' Finset.univ_nonempty entry
  have hL (i j : Fin n) : |chartInvGramOnE g p i j y| ≤ L :=
    Finset.le_sup' entry (Finset.mem_univ (i,j))
  obtain ⟨⟨i,j⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty entry
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL i j)
  have hsub : |chartInvGramOnE g p i j y - chartInvGramOnE h p i j y| ≤ L/2 := by
    rw [DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.invGramOnE_sub_eq g h p i j hy]
    calc
      _ ≤ (n : ℝ) * (n * (L * δ * B)) := by
        apply abs_sum
        intro v
        apply abs_sum
        intro w
        rw [abs_mul, abs_mul, abs_sub_comm (chartGramOnE h p w v y)]
        exact mul_le_mul (mul_le_mul (hL i w) (hdiff w v) (abs_nonneg _) hL0)
          (hh v j) (abs_nonneg _) (mul_nonneg hL0 hδ.le)
      _ = L/2 := by
        dsimp [δ]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
  have hsum := abs_add_le (chartInvGramOnE g p i j y - chartInvGramOnE h p i j y)
    (chartInvGramOnE h p i j y)
  rw [sub_add_cancel] at hsum
  change L = |chartInvGramOnE g p i j y| at hmax
  rw [← hmax] at hsum
  have hb := hh i j
  exact fun l m => (hL l m).trans (by linarith)

end RicciFlow.CoordinateJetPolynomials

end

end

section

/-! # Sharp transfer on a compact fixed-coordinate space and time box -/

noncomputable section
namespace RicciFlow.CoordinateJetPolynomials

open Filter Set Bundle DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] [NeZero (Module.finrank ℝ F)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- For a fixed target flow, space and time box, reference metric, and mixed derivative,
one smallness threshold and multiplier work for every smooth comparison Ricci flow.
The input at a point uses only intrinsic metric differences through order r+2q. -/
theorem sharp_coordinate_window {D : RealTimeInterval} (G : SolutionOn (I := I) (M := M) D)
    (hG : IsSolutionOn G) {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M) (p : M) {K : Set F} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I p).target) (dirs : List (Fin (Module.finrank ℝ F)))
    (q : ℕ) (i j : Fin (Module.finrank ℝ F)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {D' : RealTimeInterval}
      (S : SolutionOn (I := I) (M := M) D'), IsSolutionOn S → Icc a b ⊆ D'.regular →
      ∀ s ∈ Icc a b, ∀ y ∈ K, ∀ e : ℝ, 0 ≤ e → e ≤ δ →
      (∀ k ≤ dirs.length + 2*q,
        metricDerivNorm k (S.base.metric s) (G.base.metric s) R ((extChartAt I p).symm y) ≤ e) →
      |word dirs (fun z => iteratedDerivWithin q
        (fun u => chartGramOnE (S.base.metric u) p i j z) (Icc a b) s) y -
        word dirs (fun z => iteratedDerivWithin q
          (fun u => chartGramOnE (G.base.metric u) p i j z) (Icc a b) s) y| ≤ C * e := by
  classical
  let J := Icc a b
  let V := (extChartAt I p).target
  let N := dirs.length + 2*q
  have ho : IsOpen V := isOpen_extChartAt_target p
  have hin (y : F) (hy : y ∈ K) : y ∈ interior V := ho.interior_eq.symm ▸ hKt hy
  let K' := (extChartAt I p).symm '' K
  have hc : IsCompact K' := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) p).mono hKt)
  have ht' : K' ⊆ (chartAt H p).source := by
    rintro _ ⟨y,hy,rfl⟩
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target (hKt hy)
  obtain ⟨L,hL,hdirs⟩ := exists_dirFactor_bound F N
  choose Z hZ hz using fun k : ℕ => chartJet_sub_le R p hc ht' k
  let W := 1 + (∑ k ∈ Finset.range (N+1), Z k) * (N+1)
  have hZs : 0 ≤ ∑ k ∈ Finset.range (N+1), Z k := Finset.sum_nonneg (fun k _ => hZ k)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hw (k : ℕ) (hk : k ≤ N) : Z k * ((k : ℝ)+1) ≤ W := by
    have hz' := Finset.single_le_sum (s := Finset.range (N+1)) (f := Z)
      (fun l _ => hZ l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
    calc
      Z k * ((k:ℝ)+1) ≤ (∑ l ∈ Finset.range (N+1), Z l) * ((N:ℝ)+1) :=
        mul_le_mul hz' (by linarith only [hk']) (by positivity) hZs
      _ ≤ W := le_add_of_nonneg_left zero_le_one
  have hgram (i j : Fin (Module.finrank ℝ F)) : ContDiffOn ℝ ∞
      (fun z : ℝ × F => chartGramOnE (G.base.metric z.1) p i j z.2) (J ×ˢ V) :=
    chartGramOnE_joint_contDiffOn G.base.metric J (hG.smoothMetric.metricCLMSection_contMDiffOn
      hreg) p i j
  have htarg (k : ℕ) : ∃ T : ℝ, 0 < T ∧ ∀ i j s, s ∈ J → ∀ y ∈ K,
      ‖iteratedFDeriv ℝ k (chartGramOnE (G.base.metric s) p i j) y‖ ≤ T := by
    let EIdx := Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F)
    obtain ⟨T,hT,h⟩ := exists_bound_spatial_iteratedFDeriv_on_compact
      (G := fun ij : EIdx => fun s => chartGramOnE (G.base.metric s) p ij.1 ij.2)
      (fun _ => ho) isCompact_Icc (fun _ => hK) (fun _ => hKt)
      (fun ij => hgram ij.1 ij.2) k (WithTop.coe_le_coe.mpr le_top)
    exact ⟨T,hT,fun i j => h (i,j)⟩
  choose T hT htb using htarg
  let Ts := ∑ k ∈ Finset.range (N+1), T k
  have hTs (k : ℕ) (hk : k ≤ N) : T k ≤ Ts := Finset.single_le_sum (fun l _ => (hT l).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hiT (i j : Fin (Module.finrank ℝ F)) : ∃ c : ℝ, ∀ s ∈ J, ∀ y ∈ K,
      |chartInvGramOnE (G.base.metric s) p i j y| ≤ c := by
    have hh := MetricFamilySmoothOn.chartInvGramOnE_continuousOn hG.smoothMetric hreg p i j
    obtain ⟨c,hc'⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      (hh.mono (prod_mono_right (fun y hy => hin y hy)))
    exact ⟨c,fun s hs y hy => hc' (s,y) ⟨hs,hy⟩⟩
  choose Inv hiv using hiT
  let B := 1 + ∑ l, ∑ m, |Inv l m|
  have hB : 0 < B := by dsimp [B]; positivity
  have hb (l m) : Inv l m ≤ B := by
    have h₁ := Finset.single_le_sum (f := fun t => |Inv l t|) (fun t _ => abs_nonneg _) (s := .univ)
      (Finset.mem_univ m)
    have h₂ := Finset.single_le_sum (f := fun u => ∑ t, |Inv u t|)
      (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _)) (Finset.mem_univ l)
    dsimp only [B]; linarith only [le_abs_self (Inv l m),h₁,h₂]
  obtain ⟨δ,hδ,hInv⟩ := nearby_inverse_bound (I := I) (M := M) B hB
  let C₀ := L * W
  have hC₀ : 0 < C₀ := mul_pos hL hW
  let BB := max (2*B) (1 + L*Ts)
  obtain ⟨C,hC,happly⟩ := mixed_coordinate_error_bound (I := I) (M := M) dirs q i j BB
    ((by positivity : 0 ≤ 2*B).trans (le_max_left ..))
  refine ⟨C*C₀, min δ 1 / C₀, mul_nonneg hC hC₀.le, div_pos (lt_min hδ zero_lt_one) hC₀, ?_⟩
  intro D' S hS hr s hs y hy e he hsmall herr
  let g := S.base.metric s
  let h := G.base.metric s
  have he' : C₀ * e ≤ min δ 1 := by simpa only [mul_comm] using (le_div_iff₀ hC₀).mp hsmall
  have hx : (extChartAt I p).symm y ∈ K' := ⟨y,hy,rfl⟩
  have hxy := (extChartAt I p).right_inv (hKt hy)
  have hdiff (k : ℕ) (hk : k ≤ N) (l m : Fin (Module.finrank ℝ F)) :
      ‖iteratedFDeriv ℝ k (chartGramOnE g p l m) y - iteratedFDeriv ℝ k
        (chartGramOnE h p l m) y‖ ≤ W*e := by
    have hjet := hz k g h _ hx l m
    rw [hxy] at hjet
    apply hjet.trans
    have hsum : (∑ z ∈ Finset.range (k+1), metricDerivNorm z g h R ((extChartAt I p).symm y)) ≤
        ∑ _z ∈ Finset.range (k+1), e := Finset.sum_le_sum fun z hz' =>
      herr z ((Nat.le_of_lt_succ (Finset.mem_range.mp hz')).trans hk)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at hsum
    exact (mul_le_mul_of_nonneg_left hsum (hZ k)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw k hk) he)
  have hwrd (d : List (Fin (Module.finrank ℝ F))) (hd : d.length ≤ N) (l m) :
      |word d (chartGramOnE g p l m) y - word d (chartGramOnE h p l m) y| ≤ C₀*e := by
    apply (word_difference_bound ho (hKt hy) (chartGramOnE_contDiffOn g p l m)
      (chartGramOnE_contDiffOn h p l m) d).trans
    simpa only [C₀, mul_assoc] using mul_le_mul (hdirs d hd) (hdiff d.length hd l m)
      (norm_nonneg _) hL.le
  have hI (l m) : |chartInvGramOnE h p l m y| ≤ B := (hiv l m s hs y hy).trans (hb l m)
  have hI' := hInv g h p y (hin y hy) hI (fun l m => (hwrd [] (Nat.zero_le N) l m).trans
    (he'.trans (min_le_left ..)))
  have ha := happly S G hS hG hab hr hreg p (hKt hy) hs (C₀*e) (mul_nonneg hC₀.le he)
  rw [mul_assoc]
  apply ha
  · intro l m
    exact ⟨(hI' l m).trans (le_max_left ..), (hI l m).trans
      ((by linarith only [hB] : B ≤ 2*B).trans (le_max_left ..))⟩
  · intro d hd l m
    have h₁ := hwrd d hd l m
    have h₂ : |word d (chartGramOnE h p l m) y| ≤ L*Ts := (word_bound ho (hKt hy)
      (chartGramOnE_contDiffOn h p l m) d).trans (mul_le_mul (hdirs d hd)
        ((htb _ l m s hs y hy).trans (hTs _ hd)) (norm_nonneg _) hL.le)
    have h₃ := abs_add_le (word d (chartGramOnE g p l m) y - word d (chartGramOnE h p l m) y)
      (word d (chartGramOnE h p l m) y)
    rw [sub_add_cancel] at h₃
    have h₄ := he'.trans (min_le_right δ 1)
    exact ⟨(by linarith only [h₁,h₂,h₃,h₄] : _ ≤ 1+L*Ts).trans (le_max_right ..),
      h₂.trans ((by linarith : L*Ts ≤ 1+L*Ts).trans (le_max_right ..)), h₁⟩
-- End of sharp_coordinate_window

end RicciFlow.CoordinateJetPolynomials

end

end

section

/-! # The same power for the spatial and mixed metric differences at arbitrary late marks -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.CheegerGromovCompactness
open Bundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open _root_.RicciFlow.CoordinateJetPolynomials
open SolutionOn
open DifferentialGeometry.Geometry.Metric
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
/-- At every late mark, the full spatial metric estimate and every mixed coordinate
estimate hold with the same exponent and model. The constant for each seminorm is
chosen before the times and marks. Only r+2q spatial orders feed the mixed estimate. -/
theorem hamilton_windows_spatial_and_mixed_same_rate :
    ∃ L R : SmoothRiemannianMetric I M, ∃ γ : ℝ, 0 < γ ∧
      (∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        sectionalCurvature L x v w = 1 / 4) ∧
      ∀ A B : ℝ, ∀ _ : A < B, ∀ _ : B < 3 / 2,
        (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
          Tendsto t atTop (𝓝[<] T) → ∀ᶠ i in atTop, ∀ s ∈ Icc A B, ∀ x : M,
            let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
            metricDerivNorm k (S.base.metric s) (scalarMarkedRoundMetric L s) R x ≤
              C * (T-t i)^γ) ∧
        ∀ (z : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I z).target →
          ∀ (dirs : List (Fin (Module.finrank ℝ E))) (q : ℕ) (j l : Fin (Module.finrank ℝ E)),
            ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ → ℝ) (p : ℕ → M) (hp : ∀ i, t i ∈ P.D.carrier),
              Tendsto t atTop (𝓝[<] T) → ∀ᶠ i in atTop,
                let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
                ∀ s ∈ Icc A B, ∀ y ∈ K,
                  |word dirs (fun x => iteratedDerivWithin q
                    (fun u => chartGramOnE (S.base.metric u) z j l x) (Icc A B) s) y -
                  word dirs (fun x => iteratedDerivWithin q
                    (fun u => chartGramOnE (scalarMarkedRoundMetric L u) z j l x) (Icc A B) s) y| ≤
                    C * (T-t i)^γ := by
  classical
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; norm_num⟩
  obtain ⟨L,R,γ,hγ,hsec,hsp⟩ := hamilton_marked_windows_common_spatial_rate P hT hM hpos hD
  refine ⟨L,R,γ,hγ,hsec,?_⟩
  intro A B hAB hB
  refine ⟨hsp A B hB,?_⟩
  intro z K hK hKt dirs q j l
  have ha : A-1 < 3/2 := by linarith only [hAB,hB]
  let G := scalarMarkedRoundSolution L (A-1) ha
  have hsol := scalarMarkedRoundSolution_isSolutionOn hM L hsec ha
  have hreg : Icc A B ⊆ (RealTimeInterval.closedOpen (A-1) (3/2) ha).regular :=
    fun s hs => ⟨by linarith only [hs.1], hs.2.trans_lt hB⟩
  obtain ⟨C,δ,hC,hδ,hlocal⟩ := sharp_coordinate_window G hsol hAB hreg R z hK hKt dirs q j l
  choose H hH hpower using hsp A B hB
  let N := dirs.length + 2*q
  let Z := ∑ k ∈ Finset.range (N+1), H k
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun k _ => hH k
  refine ⟨C*Z, mul_nonneg hC hZ,?_⟩
  intro t p hp ht
  obtain ⟨_,_,_,hw⟩ := hamilton_marked_window_solution_data P hT hM hpos hD
  let b := (B + 3/2)/2
  have hb : b < 3/2 := by dsimp only [b]; linarith
  have hb' : B < b := by dsimp only [b]; linarith
  have hslab := (hw t p hp ht A b (hAB.trans hb') hb).2.1
  have hρ : Tendsto (fun i => T - t i) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub (ht.mono_right nhdsWithin_le_nhds)
  have hc : Tendsto (fun i => Z*(T-t i)^γ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hγ.ne', mul_zero] using
      (((Real.continuous_rpow_const hγ.le).continuousAt (x := 0)).tendsto.comp hρ).const_mul Z
  have hh := Filter.eventually_all.mpr (fun k : Fin (N+1) => hpower k t p hp ht)
  filter_upwards [hh, hslab,hc.eventually_lt_const hδ,ht.eventually self_mem_nhdsWithin]
    with i hi hS hsmall hti
  dsimp only
  intro s hs y hy
  let S := markedParabolicFlow P hT hM hpos hD (t i) (p i) (hp i)
  have hregular : Icc A B ⊆ (parabolicInterval P.D (t i) (P.S.scalar (t i) (p i)) (hp i)).regular :=
    fun s hs => hS.2.2 ⟨by linarith only [hs.1],hs.2.trans_lt hb'⟩
  have hpos' := Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt hti)) γ
  rw [mul_assoc]
  apply hlocal S hS.1 hregular s hs y hy (Z*(T-t i)^γ) (mul_nonneg hZ hpos') hsmall.le
  intro k hk
  exact (hi ⟨k,Nat.lt_succ_of_le hk⟩ s hs _).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hH j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hpos')
-- End of hamilton_windows_spatial_and_mixed_same_rate

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

end

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Convergence.ScalingLimit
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

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalPointedFlowLimit
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Evaluation
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.ClosedInterval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowTimeJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Compactness.SmoothFlowLimit
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SameManifoldWindowCompactness
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BonnetMyers
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactGlobalization
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Mathlib.Algebra.QuadraticDiscriminant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.Solution

/-! # Curvature on every plane of every sufficiently late scalar record

The final two theorems prove uniform scalar curvature one and uniform sectional
curvature one sixth for the actual record rescalings of a closed three-manifold
with initially positive Ricci curvature. This file includes the book's compactness,
roundness, global comparison and sectional-pinching dependencies.

Check with Lean 4.35.0-rc3 at DifferentialGeometry revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342. Build the public imports, then run
`lake env lean -DwarningAsError=true RecordSliceCurvature.lean`.
-/

/-! # The comparison diffeomorphism of Figure 1.12

The limit of Hamilton's record rescalings has sectional curvature one sixth
at time zero. Bonnet–Myers makes it compact. At a sufficiently late index,
the comparison embedding is defined on the whole limit and its image is the
whole original manifold. Pulling the limiting metric back by the inverse
of this diffeomorphism gives a metric on the original manifold with the
same sectional curvature on every tangent two-plane.

This file includes the record limit from Figures 1.10 and 1.11, and its transfer.
With Lean 4.35.0-rc3 and the public DifferentialGeometry library at commit
`10ddf1ae376ca4679fbeca5631e37de9f1a32342`, build the imports and run
`lake env lean -DwarningAsError=true Figure111Transfer.lean`.
-/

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
-- End of normSq_traceFreeRicci_three

/-- Zero scalar defect forces the trace-free Ricci tensor itself to vanish at the point. -/
theorem traceFreeRicci_eq_zero_of_defect_eq_zero (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 = 0) :
    metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0 :=
  (normSq0S_eq_zero_iff g x 2 _).mp ((normSq_traceFreeRicci_three hdim g x).trans h)
-- End of traceFreeRicci_eq_zero_of_defect_eq_zero

end DifferentialGeometry.Geometry.Curvature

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
-- End of TerminalTimeLimit.tendsto_patch_scalar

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
-- End of TerminalTimeLimit.tendsto_patch_ricciNormSq

end DifferentialGeometry.PDE.RicciFlow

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
-- End of patchIndex_strictMono

/-- The restriction of the actual pointed comparison embedding to the ball. -/
def patchMap (k i : ℕ) : L.pullbacks.patch k → (X.term (L.patchIndex k i)).M :=
  fun z => L.maps.map (L.pullbacks.subseq (i + L.pullbacks.offset k)) z

theorem patchMap_isLocalDiffeomorph (k i : ℕ) : IsLocalDiffeomorph I I ∞ (L.patchMap k i) := by
  let j := L.pullbacks.subseq (i + L.pullbacks.offset k)
  exact isLocalDiffeomorph_restrict_open (L.pullbacks.patch k)
    (fun z => (L.maps.partialDiffeomorph j).isLocalDiffeomorphAt I I ∞
      (L.pullbacks.domain k i z.property))
-- End of patchMap_isLocalDiffeomorph

theorem patchMetric_eq_localPullMetric (k i : ℕ) (t : ℝ) :
    (L.pullbacks.pullback k i).base.metric t =
      localPullMetric ((X.term (L.patchIndex k i)).S.base.metric t) (L.patchMap k i)
        (L.patchMap_isLocalDiffeomorph k i) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner]
  exact L.pullbacks.inner_eq k i t x v w
-- End of patchMetric_eq_localPullMetric

variable [I.Boundaryless]

theorem patch_scalar_eq (k i : ℕ) (t : ℝ) (z : L.pullbacks.patch k) :
    metricScalarAt ((L.pullbacks.pullback k i).base.metric t) z =
      (X.term (L.patchIndex k i)).S.scalar t (L.patchMap k i z) := by
  rw [L.patchMetric_eq_localPullMetric]
  exact metricScalarAt_localPull _ _ _ _
-- End of patch_scalar_eq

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
-- End of patch_ricciNormSq_eq

/-- Scalar curvature at the images of a fixed limit point converges to its intrinsic
value on the limit. Smooth convergence is measured after pulling back to one ball. -/
theorem tendsto_source_scalar (k : ℕ) (z : L.pullbacks.patch k) {t : ℝ}
    (ht : t ∈ Icc (-a) 0) :
    Tendsto (fun i => (X.term (L.patchIndex k i)).S.scalar t (L.patchMap k i z)) atTop
      (𝓝 (metricScalarAt (L.metric t) (z : L.limit.M))) := by
  have h := L.tendsto_patch_scalar k z ht
  simpa only [L.patch_scalar_eq, metricScalarAt_restrictOpen] using h
-- End of tendsto_source_scalar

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
-- End of tendsto_source_ricciNormSq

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
-- End of marked_scalar_eq_of_normalized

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
-- End of recordLimit_marked_scalar_one

end HamiltonPositiveRicci

end DifferentialGeometry.PDE.RicciFlow

end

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
-- End of record_traceFreeRicci_tendsto_zero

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
-- End of recordLimit_traceFreeRicciNormSq_eq_zero

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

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
-- End of recordLimit_mark_and_traceFreeRicci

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
-- End of exists_recordLimit_mark_and_traceFreeRicci

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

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
-- End of differential_metricScalar_eq_zero_of_traceFreeRicci_eq_zero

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
-- End of metricScalar_eq_one_of_traceFreeRicci_eq_zero

end DifferentialGeometry.Geometry.Curvature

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
-- End of sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero

end DifferentialGeometry.Geometry.Curvature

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
-- End of recordLimit_scalar_and_sectional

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
-- End of exists_recordLimit_scalar_and_sectional

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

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
-- End of recordLimit_compactSpace

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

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
-- End of eventually_global_comparison

end DifferentialGeometry.PDE.RicciFlow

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

-- End of tendstoUniformly_source_scalar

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

-- End of hamilton_records_tendstoUniformly_scalar_one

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

-- End of hamilton_records_eventually_sectional_close_to_one_sixth

end HamiltonPositiveRicci
end DifferentialGeometry.PDE.RicciFlow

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
-- End of exists_scalarHistoryMaximum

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
-- End of tendsto_scalarHistoryMaximum_at_singularity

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
-- End of pointSelection_of_scalar_records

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
-- End of uniform_scalar_at_high_records

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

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
-- End of tendstoUniformly_scalar_div_historyMaximum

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
-- End of eventually_scalar_above_at_singularity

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
-- End of tendstoUniformly_remainingTime_mul_scalar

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
-- End of eventually_sectional_div_scalar_close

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
-- End of eventually_remainingTime_sectional_close_to_quarter

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

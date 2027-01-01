/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.Compactness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.AncientPointedFlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-!
# Ancient pointed compactness with complete terminal metric

Scalar noncollapse at time zero and local bounds for every curvature derivative
on bounded backward cylinders give a genuine ancient limiting solution. The
terminal metric is complete. The theorem keeps the actual local pullback maps,
their equality with the terminal pointed convergence maps, and convergence at
all times up to and including zero. Earlier-time completeness is not claimed.

This specializes the pinned local-solution compactness and ancient-gluing APIs
to the canonical `PointedFlowSeq` object. No injectivity bound or limiting flow
is assumed. The distinction between reference-time and all-time completeness
is discussed by Topping, arXiv:1110.3714v1, Theorems 1.2 and 1.6.
-/
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open PDE.RicciFlow Geometry.Curvature Integral.Measure
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle PointedFlowData.topology
  PointedFlowData.charted PointedFlowData.smooth PointedFlowData.t2
  PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem local_diffeomorph_subtype_comp
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H N] (U : Opens N)
    (f : M → U) (hf : IsLocalDiffeomorph I I ∞ f) :
    IsLocalDiffeomorph I I ∞ (Subtype.val ∘ f) :=
  isLocalDiffeomorph_comp (I := I) (J := I) (K := I)
    (isLocalDiffeomorph_subtype_val (I := I) U) hf

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem pull_metric_restrict_open
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (U : Opens N) (f : M → U)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hv : IsLocalDiffeomorph I I ∞ (Subtype.val ∘ f)) :
    localPullMetric (g.restrictOpen U) f hf = localPullMetric g (Subtype.val ∘ f) hv := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
  rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := I) (J := I) U f x]
  rfl

/-- An ancient sequence with local curvature derivative bounds and scalar
noncollapse at time zero has an ancient smooth limit complete at time zero.
The conclusion ties the local flow pullbacks to the terminal convergence maps. -/
theorem PointedFlowSeq.exists_ancient_limit_of_scalar_noncollapse
    (X : PointedFlowSeq.{u, uE, uH} I)
    (hcarrier : Iic (0 : ℝ) ⊆ X.D.carrier) (hregular : Iio (0 : ℝ) ⊆ X.D.regular)
    (hcompact : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      IsCompact (riemannianClosedBallOf ((X.term i).S.base.metric 0) (X.term i).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → ∀ T : ℝ, 0 < T → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc (-T) 0, ∀ x ∈ riemannianClosedBallOf
          ((X.term i).S.base.metric 0) (X.term i).basepoint R,
          curvDerivNorm m ((X.term i).S.base.metric t) x ≤ B)
    {κ : ℝ} (hκ : 0 < κ)
    (hnoncollapse : ∀ i (p : (X.term i).M) a, 0 < a →
      (∀ y ∈ riemannianBallOf ((X.term i).S.base.metric 0) p a,
        metricScalarAt ((X.term i).S.base.metric 0) y ≤ (a ^ 2)⁻¹) →
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.term i).M ((X.term i).S.base.metric 0)
          (riemannianBallOf ((X.term i).S.base.metric 0) p a)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, uE, uH} I)
        (F : PointedRiemannianConvergenceMaps X.atZero P f) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf ((X.term (f i)).S.base.metric 0)
            (X.term (f i)).basepoint R ⊆ F.target i) ∧
        ∃ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
          (∀ k, (V k : Set P.M) =
            riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
          (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) ∧
          ∃ (φ : ∀ k j, N k ≤ j → V k → (X.term (f j)).M)
            (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)),
            (∀ k j (hj : N k ≤ j) (z : V k), φ k j hj z = F.map j z) ∧
            ∃ G : ℝ → SmoothRiemannianMetric I P.M,
              G 0 = P.metric ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
                (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
              ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
                ∀ k (K : Set (V k)), IsCompact K → ∀ m : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
                    ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
                      metricDerivNormSupOn K m
                        (localPullMetric ((X.term (f (ψ i))).S.base.metric t)
                          (φ k (ψ i) hi) (hφ k (ψ i) hi))
                        ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  have hjets0 : ∀ R : ℝ, 0 < R → ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ i in atTop, HasLocalCurvDerivBound (X.atZero.obj i) (X.atZero.obj i).basepoint R m B := by
    intro R hR m
    obtain ⟨B, hB, hb⟩ := hjets R hR 1 zero_lt_one m
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb] with i hi x hx
    exact hi 0 ⟨by norm_num, le_rfl⟩ x hx
  obtain ⟨f, hf, P, F, C, hC, hPc, hPconn, hcapture⟩ :=
    exists_complete_pointed_limit_of_scalar_noncollapse X.atZero hcompact hjets0 hκ hnoncollapse
  let W : ∀ (_ : ℕ) (i : ℕ), Opens (X.term i).M := fun _ _ => ⊤
  let h : ∀ k i, ℝ → SmoothRiemannianMetric I (W k i) :=
    fun k i t => ((X.term i).S.base.metric t).restrictOpen (W k i)
  let : ∀ k i, SigmaCompactSpace (W k i) := fun k i =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I (W k i).isOpen)
  have hball : ∀ k : ℕ, ∀ᶠ i in atTop,
      riemannianClosedBallOf ((X.term i).S.base.metric 0) (X.term i).basepoint
        ((k + 1 : ℕ) : ℝ) ⊆ W k i := fun _ => Eventually.of_forall fun _ => subset_univ _
  have hsol : ∀ k : ℕ, ∀ᶠ i in atTop, IsSolutionOn ({ base.metric := h k i } :
      SolutionOn (I := I) (M := W k i)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))) := by
    intro k
    apply Eventually.of_forall
    intro i
    let D := RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
      (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hs : IsSolutionOn ((X.term i).S.timeRestrict D) :=
      isSolutionOn_timeRestrict (X.term i).isSolution
        (fun _ ht => hcarrier ht.2) (fun _ ht => hregular ht.2)
    let : SigmaCompactSpace (W k i) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (W k i).isOpen)
    exact isSolutionOn_restrictOpen ((X.term i).S.timeRestrict D) hs (W k i)
  have hzero : ∀ k : ℕ, ∀ᶠ i in atTop,
      h k i 0 = ((X.term i).S.base.metric 0).restrictOpen (W k i) :=
    fun _ => Eventually.of_forall fun _ => rfl
  have hjetsW : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k i,
        (x : (X.term i).M) ∈ riemannianClosedBallOf
          ((X.term i).S.base.metric 0) (X.term i).basepoint ((k + 1 : ℕ) : ℝ) →
        curvDerivNorm m (h k i t) x ≤ B := by
    intro k m
    obtain ⟨B, hB, hb⟩ := hjets ((k + 1 : ℕ) : ℝ) (by positivity)
      ((k + 1 : ℕ) : ℝ) (by positivity) m
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb] with i hi t ht x hx
    change curvDerivNorm m (((X.term i).S.base.metric t).restrictOpen (W k i)) x ≤ B
    rw [curvDerivNorm_restrictOpen]
    exact hi t ht x.val hx
  have hcompat : ∀ k l : ℕ, ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-((min k l + 1 : ℕ) : ℝ)) 0,
      (h k i t).restrictOpenOfSubset (inf_le_left : W k i ⊓ W l i ≤ W k i) =
        (h l i t).restrictOpenOfSubset (inf_le_right : W k i ⊓ W l i ≤ W l i) :=
    fun _ _ => Eventually.of_forall fun _ _ _ => rfl
  obtain ⟨V, N, hV, hN, φ, hφ, hmap, G, hG0, hG, ψ, hψ, hconv⟩ :=
    exists_ancient_flow_limit_of_pointed_convergence_of_local_solutions hf F C hC hPc hPconn
      W h hball hsol hzero hjetsW hcompat
  let φ' : ∀ k j, N k ≤ j → V k → (X.term (f j)).M :=
    fun k j hj z => (φ k j hj z).val
  have hφ' (k j : ℕ) (hj : N k ≤ j) : IsLocalDiffeomorph I I ∞ (φ' k j hj) :=
    local_diffeomorph_subtype_comp (I := I) (N := (X.term (f j)).M)
      (W k (f j)) (φ k j hj) (hφ k j hj)
  refine ⟨f, hf, P, F, C, hC, hPc, hPconn, hcapture, V, N, hV, hN,
    φ', hφ', hmap, G, hG0, hG, ψ, hψ, ?_⟩
  intro k K hK m η hη
  obtain ⟨j₀, hj₀⟩ := hconv k K hK m η hη
  refine ⟨j₀, fun i hi => ?_⟩
  obtain ⟨hNi, hh⟩ := hj₀ i hi
  refine ⟨hNi, fun t ht => ?_⟩
  have heq : localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hNi) (hφ k (ψ i) hNi) =
      localPullMetric ((X.term (f (ψ i))).S.base.metric t)
        (φ' k (ψ i) hNi) (hφ' k (ψ i) hNi) := by
    exact pull_metric_restrict_open (I := I) (N := (X.term (f (ψ i))).M)
      ((X.term (f (ψ i))).S.base.metric t) (W k (f (ψ i)))
      (φ k (ψ i) hNi) (hφ k (ψ i) hNi) (hφ' k (ψ i) hNi)
  rw [← heq]
  exact hh t ht
end DifferentialGeometry.CheegerGromovCompactness

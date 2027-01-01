/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.BoundedLocalFlow
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition

/-! # Local flow compactness on one closed slab and one subsequence -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Actual source flows with only local uniform geometry produce a complete
bounded limit on the common slab. The returned local embeddings land in the
original manifolds and pull back their actual metrics. -/
theorem exists_complete_bounded_limit_of_actual_flows
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a))
    {τ c : ℝ} (hc : 0 < c) (hcτ : c < τ)
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (hg : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-τ) 0))
    (hzero : ∀ i, g i 0 = (X.obj i).metric)
    (hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-c) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint ((k + 1 : ℕ) : ℝ),
        curvDerivNorm m (g i t) x ≤ B)
    {K0 : ℝ}
    (hbound : ∀ k : ℕ, ∀ᶠ i in atTop, ∀ t ∈ Icc (-c) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint ((k + 1 : ℕ) : ℝ),
        curvDerivNorm 0 (g i t) x ≤ K0) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, uE, uH} I) (F : PointedRiemannianConvergenceMaps X P f),
        (∃ C : MetricConvergenceData F,
          ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
          riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆ F.target n) ∧
        ∃ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
          (∀ k, (V k : Set P.M) =
            riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
          Monotone V ∧ (∀ x : P.M, ∃ k, x ∈ V k) ∧
          (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) ∧
          ∃ (φ : ∀ k j, N k ≤ j → V k → (X.obj (f j)).M)
            (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)),
            (∀ k j (hj : N k ≤ j) (z : V k), φ k j hj z =
              F.map j z) ∧
            ∃ G : ℝ → SmoothRiemannianMetric I P.M,
              G 0 = P.metric ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
                (RealTimeInterval.closed (-c) 0 (neg_nonpos.mpr hc.le))) ∧
              (∀ t ∈ Icc (-c) 0, RiemannianMetricComplete (G t)) ∧
              (∀ t ∈ Icc (-c) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ K0) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-c) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (g (f i) t) (φ k (i) hi) (hφ k (i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  let W : ∀ (_ : ℕ) (i : ℕ), Opens (X.obj i).M := fun _ _ => ⊤
  let h : ∀ k i, ℝ → SmoothRiemannianMetric I (W k i) :=
    fun k i t => (g i t).restrictOpen (W k i)
  have hsol (k : ℕ) : ∀ᶠ i in atTop,
      IsSolutionOn ({ base.metric := h k i } : SolutionOn (I := I) (M := W k i)
        (RealTimeInterval.closed (-τ) 0 (neg_nonpos.mpr (hc.trans hcτ).le))) := by
    apply Eventually.of_forall
    intro i
    let _ : SigmaCompactSpace (W k i) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (W k i).isOpen)
    exact isSolutionOn_restrictOpen
      ({ base.metric := g i } : SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-τ) 0 (neg_nonpos.mpr (hc.trans hcτ).le)))
      ((hg i).isSolutionOn (uniqueDiffOn_Icc (neg_neg_of_pos (hc.trans hcτ)))) (W k i)
  have hlocaljets (k m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-c) 0, ∀ x : W k i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint
        ((k + 1 : ℕ) : ℝ) → curvDerivNorm m (h k i t) x ≤ B := by
    obtain ⟨B, hB, hb⟩ := hjets k m
    refine ⟨B, hB, hb.mono fun i hi t ht x hx => ?_⟩
    simpa only [h, curvDerivNorm_restrictOpen] using hi t ht x hx
  have hlocalbound (k : ℕ) : ∀ᶠ i in atTop, ∀ t ∈ Icc (-c) 0, ∀ x : W k i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint
        ((k + 1 : ℕ) : ℝ) → curvDerivNorm 0 (h k i t) x ≤ K0 := by
    exact (hbound k).mono fun i hi t ht x hx => by
      simpa only [h, curvDerivNorm_restrictOpen] using hi t ht x hx
  obtain ⟨f, hf, P, F, hC, hcomplete, hconn, htarget,
    V, N, hV, hmono, hcover, hsrc, φ, hφ, hmap, G, hG0, hGsol, hGcomplete, hGbound, hconv⟩ :=
    exists_complete_bounded_common_slab_flow_limit X hcompact hvol hc hcτ W h
      (fun _ => Eventually.of_forall fun _ => subset_univ _) hsol
      (fun k => Eventually.of_forall fun i => congrArg
        (fun q : SmoothRiemannianMetric I (X.obj i).M => q.restrictOpen (W k i)) (hzero i))
      hlocaljets hlocalbound
      (fun _ _ => Eventually.of_forall fun _ _ _ => rfl)
  let φ' : ∀ k i, N k ≤ i → V k → (X.obj (f i)).M :=
    fun k i hi => Subtype.val ∘ φ k i hi
  have hφ' (k i : ℕ) (hi : N k ≤ i) : IsLocalDiffeomorph I I ∞ (φ' k i hi) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (W k (f i))) (hφ k i hi)
  have hpull (k i : ℕ) (hi : N k ≤ i) (t : ℝ) :
      localPullMetric (h k (f i) t) (φ k i hi) (hφ k i hi) =
        localPullMetric (g (f i) t) (φ' k i hi) (hφ' k i hi) := by
    change localPullMetric ((g (f i) t).restrictOpen _) _ _ = _
    rw [← localPullMetric_subtype_val]
    exact localPullMetric_comp _ _ _ _ _ _
  refine ⟨f, hf, P, F, hC, hcomplete, hconn, htarget,
    V, N, hV, hmono, hcover, hsrc, φ', hφ', hmap,
    G, hG0, hGsol, hGcomplete, hGbound, ?_⟩
  intro k A hA p ε hε
  obtain ⟨i0, hi0⟩ := hconv k A hA p ε hε
  refine ⟨i0, fun i hi => ?_⟩
  obtain ⟨hNi, hb⟩ := hi0 i hi
  refine ⟨hNi, fun t ht => ?_⟩
  rw [← hpull]
  exact hb t ht

end RicciFlow.Pseudolocality.Compactness

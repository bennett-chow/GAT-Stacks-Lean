/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.RescaledSolitonFlows
import CheegerColdingNaber.Geometry.RicciFlow.SelectedBlowups
import CheegerColdingNaber.Geometry.RicciFlow.RicciFlatLimit
import CheegerColdingNaber.Geometry.Convergence.Curvature
import CheegerColdingNaber.Geometry.Curvature.ScalarNoncollapseScaling

/-!
# Complete nonflat Ricci-flat blowups of shrinking solitons

Starting from the original superquadratic curvature sequence, this constructs
selected scales and actual rescaled flows, then extracts the complete nonflat
Ricci-flat terminal limit with its prescribed maps and Euclidean volume growth.
The original soliton's scalar noncollapse remains an explicit geometric input;
no limiting manifold, flow, injectivity estimate or ALE end is assumed.
Source: CFSZ arXiv:1903.09181v2, Section 2.5, Proposition 8, analytic part.
-/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle PointedFlowData.topology
  PointedFlowData.charted PointedFlowData.smooth PointedFlowData.t2
  PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A superquadratic sequence in a scalar-noncollapsed normalized shrinker
constructs a complete nonflat Ricci-flat limit of its actual rescalings. -/
theorem normalizedShrinker_exists_complete_nonflat_ricci_flat_blowup
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hdim : 2 ≤ Module.finrank ℝ E)
    (o : M) (y : ℕ → M)
    (hy : ∀ n, 0 < Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n))))
    (hbase : Tendsto (fun n => ((riemannianEDistOf g o (y n)).toReal + 1) ^ 2 /
      Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n)))) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ)
    (hnoncollapse : ∀ p r, 0 < r →
      (∀ z ∈ riemannianBallOf g p r, metricScalarAt g z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g p r)) :
    let Q : M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
    ∃ (φ : ℕ → ℕ) (x : ℕ → M) (hx : ∀ n, 0 < Q (x n)), StrictMono φ ∧
      Pairwise (fun i j => 3 < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => Q (x n)) atTop atTop ∧
      Tendsto (fun n => ((riemannianEDistOf g o (x n)).toReal + 1) ^ 2 / Q (x n))
        atTop (𝓝 0) ∧
      (∀ n, (riemannianEDistOf g (x n) (y (φ n))).toReal < 2 / 3) ∧
      let X := canonicalRescaledPointedFlowSeq g f 1 zero_le_one h.1 h.2.1
        x (fun n => Q (x n)) hx
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (P : PointedRiemannianManifold I)
        (F : PointedRiemannianConvergenceMaps X.atZero P ψ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf (scaleMetric (Q (x (ψ i))) (hx (ψ i)) g) (x (ψ i)) R ⊆
            F.target i) ∧
        (∀ z : P.M, metricRicciAt P.metric z = 0) ∧
        (∀ z : P.M, metricScalarAt P.metric z = 0) ∧
        Real.sqrt (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 ∧
        metricRm04At P.metric P.basepoint ≠ 0 ∧
        (∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R)) ∧
        ¬ CompactSpace P.M := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let Q : M → ℝ := fun z => Real.sqrt (normSq0S g z 4 (metricRm04 g z))
  obtain ⟨φ, x, hx, hφ, hsep, hdiv, hratio, hnorm, hjets⟩ :=
    normalizedShrinker_exists_controlled_blowups h hdim o y hy hbase
  let X := canonicalRescaledPointedFlowSeq g f 1 zero_le_one h.1 h.2.1
    x (fun n => Q (x n)) hx
  have hzero (i : ℕ) : (X.term i).S.base.metric 0 = scaleMetric (Q (x i)) (hx i) g :=
    canonicalRescaledPointedFlowSeq_metric_zero g f 1 zero_le_one h.1 h.2.1 x _ hx i
  have hmetric (i : ℕ) (t : ℝ) : (X.term i).S.base.metric t =
      scaleMetric (Q (x i)) (hx i) (canonicalMetricFamily g f 1 h.1 h.2.1 (t / Q (x i))) :=
    canonicalRescaledPointedFlowSeq_metric g f 1 zero_le_one h.1 h.2.1 x _ hx i t
  obtain ⟨ψ, hψ, P, F, C, hC, hPc, hconn, hcapture, hRic, hscalar, hvol, hnc⟩ :=
    X.exists_complete_ricci_flat_limit_of_small_scalar (Subset.refl _) (Subset.refl _)
      (fun R _ => Eventually.of_forall fun i => by
        change IsCompact (riemannianClosedBallOf ((X.term i).S.base.metric 0) (x i) R)
        rw [hzero]
        exact (h.1.scaleMetric (Q (x i)) (hx i)).closedEBall_isCompact (x i) R)
      (fun R hR T hT m => by
        obtain ⟨B, hB, hb⟩ := hjets m R hR.le T hT.le
        refine ⟨B, hB, ?_⟩
        filter_upwards [hb] with i hi t ht z hz
        rw [hmetric]
        rw [hzero] at hz
        exact hi z hz t ht)
      hκ
      (fun i p r hr hs => by
        rw [hzero] at hs ⊢
        exact scalar_noncollapse_scaleMetric g κ hnoncollapse (Q (x i)) (hx i) p hr hs)
      (fun R hR _T _ ε hε => by
        filter_upwards [normalizedShrinker_eventually_small_on_rescaled_canonical_past h o
          x (fun n => Q (x n)) hx hratio hR.le hε] with i hi t ht z hz
        rw [hmetric]
        rw [hzero] at hz
        exact (hi z hz (t / Q (x i)) (div_nonpos_of_nonpos_of_nonneg ht.2 (hx i).le)).1)
  have hone : Real.sqrt
      (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 := by
    have ht := F.tendsto_curvatureNorm C hC P.basepoint
    have heq (i : ℕ) : Real.sqrt
        (normSq0S (X.atZero.obj (ψ i)).metric (F.map i P.basepoint) 4
          (metricRm04At (X.atZero.obj (ψ i)).metric (F.map i P.basepoint))) = 1 := by
      change Real.sqrt (normSq0S ((X.term (ψ i)).S.base.metric 0)
        (F.partialDiffeomorph i P.basepoint) 4
        (metricRm04At ((X.term (ψ i)).S.base.metric 0) (F.partialDiffeomorph i P.basepoint))) = 1
      rw [F.basepoint_map]
      change Real.sqrt (normSq0S ((X.term (ψ i)).S.base.metric 0) (x (ψ i)) 4
        (metricRm04At ((X.term (ψ i)).S.base.metric 0) (x (ψ i)))) = 1
      rw [hzero]
      exact (hnorm (ψ i)).2
    simp only [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hnonflat : metricRm04At P.metric P.basepoint ≠ 0 := by
    intro hz
    have hh := (normSq0S_eq_zero_iff P.metric P.basepoint 4 _).mpr hz
    rw [hh, Real.sqrt_zero] at hone
    exact zero_ne_one hone
  refine ⟨φ, x, hx, hφ, hsep, hdiv, hratio, fun n => (hnorm n).1,
    ψ, hψ, P, F, C, hC, hPc, hconn, ?_, hRic, hscalar, hone, hnonflat, hvol, hnc⟩
  intro R hR
  filter_upwards [hcapture R hR] with i hi
  change riemannianClosedBallOf ((X.term (ψ i)).S.base.metric 0) (x (ψ i)) R ⊆ _ at hi
  rwa [hzero] at hi

end DifferentialGeometry.PDE.RicciFlow.Soliton

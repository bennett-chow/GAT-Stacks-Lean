/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupMarkedLimit
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainMetric
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseApproximation
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Monotonicity
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scaling

/-! # Coherent compact embeddings between closed blowups and the physical steady metric -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Metric RicciFlow.Geometry DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩


attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
local notation "I₄" => 𝓘(ℝ, Euc 4)


namespace MarkedSpatialLimit
open CanonicalMetricCompactness
variable {B} {ρ : ℕ → ℕ} {s : ℝ} {m : ℕ → S.Space}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {x₀ : M}
    (L : B.MarkedSpatialLimit ρ s m g x₀)

/-- The coherent partial diffeomorphism from each original closed stage into the
actual physical steady manifold at the retained time. -/
def closedToSteady (k : ℕ) : PartialDiffeomorph I₄ I₄ S.Space M ∞ :=
  (L.limit.maps.partialDiffeomorph k).symm.trans L.identification.toPartialDiffeomorph

/-- The marked closed point maps exactly to the marked steady point. -/
theorem closedToSteady_marked (k : ℕ) : L.closedToSteady k (m (L.limit.subseq k)) = x₀ := by
  change L.identification ((L.limit.maps.partialDiffeomorph k).symm
    ((B.spatialSequence ρ s m).obj (L.limit.subseq k)).basepoint) = _
  rw [← L.limit.maps.basepoint_map k]
  exact (congrArg L.identification ((L.limit.maps.partialDiffeomorph k).left_inv
    (L.limit.maps.base_mem k))).trans L.marked

/-- The coherent forward embeddings give intrinsic smooth convergence on all compact
sets inside any fixed relatively compact open part of the prescribed steady manifold. -/
theorem eventually_steady_embedding_metric_close (U : TopologicalSpace.Opens M)
    {Kbuffer : Set M} (hc : IsCompact Kbuffer) (hU : (U : Set M) ⊆ Kbuffer)
    (K : Set U) (hK : IsCompact K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ F : C(U,S.Space), ∃ hF : IsSmoothEmbedding I₄ I₄ ∞ F,
      (∀ x : U, F x = (L.closedToSteady k).symm x) ∧
      metricDerivNormSupOn K p
        (immersionInducedMetric ((B.solution (ρ (L.limit.subseq k))).base.metric s)
          hF.isImmersion) (g.restrictOpen U) (g.restrictOpen U) < ε := by
  have he : Diffeomorph.pullbackMetricCross L.limit.limit.metric L.identification.symm = g :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mp
      ((Diffeomorph.pullbackMetricCross_eq_localPullMetric g L.identification).trans L.metric)
  obtain ⟨N,hN⟩ := pointedMaps_eventually_fixedDomain_metric_close L.limit.maps
    L.limit.convergence.metrics L.canonical L.identification.symm U Kbuffer hc hU K hK p ε hε
  filter_upwards [eventually_ge_atTop N] with k hk
  obtain ⟨F,hF,hmap,hclose⟩ := hN k hk
  rw [he] at hclose
  exact ⟨F,hF,hmap,hclose⟩

/-- After a prescribed second rescaling, on any fixed-radius closed stage ball,
the inverse comparison map exists and
its pullback of the physical steady metric differs from the actual closed metric by
at most the prescribed error through any prescribed covariant derivative order. -/
theorem eventually_scaled_closedBall_inverse_approximation (c : ℝ) (hc : 0 < c)
    (R : ℝ) (hR : 0 ≤ R) (p : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ k in atTop,
      let gk := scaleMetric c hc ((B.solution (ρ (L.limit.subseq k))).base.metric s)
      let A := riemannianClosedBallOf gk (m (L.limit.subseq k)) R
      A ⊆ (L.closedToSteady k).source ∧
        Nonempty (MapMetricApproximationOn A ε p (L.closedToSteady k) gk (scaleMetric c hc g)) := by
  let P := L.limit.limit.scaleMetric c hc
  let F := L.limit.maps.scaleMetric c hc
  let C := L.limit.convergence.metrics.scaleMetric c hc
  have hcanon := L.limit.convergence.metrics.scaleMetric_domain_eq_canonical L.canonical c hc
  have he : localPullMetric (scaleMetric c hc g) L.identification
      L.identification.isLocalDiffeomorph = P.metric := by
    rw [localPullMetric_scaleMetric,L.metric]
    rfl
  let A₀ := riemannianClosedBallOf P.metric P.basepoint (2 * (R + 1) + 1)
  let K := riemannianClosedBallOf P.metric P.basepoint (2 * (R + 1) + 2)
  have h₀ : RiemannianMetricComplete L.limit.limit.metric :=
    ⟨MetricComplete.complete L.limit.limit L.limit.limit_complete⟩
  have hcompact : RiemannianMetricComplete P.metric := h₀.scaleMetric c hc
  have hpcomplete : MetricComplete P := hcompact.complete
  have hi : A₀ ⊆ interior K := by
    intro z hz
    apply Geometry.Metric.riemannianBallOf_subset_interior_riemannianClosedBallOf
    exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (show 0 ≤ 2 * (R + 1) + 1 by linarith)).mpr (by linarith))
  have href (k : ℕ) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    rw [show C.domain k = canonicalSourceData F k from hcanon k]
    rfl
  filter_upwards [F.eventually_ball_subset_image_closed_ball C href hpcomplete
    P.basepoint (A := R + 1) (R := 2 * (R + 1) + 1) (L := 2) (by norm_num) (by linarith),
    C.eventually_inverse_map_metric_approximation hcanon K
      (hcompact.closedEBall_isCompact _ _) p hε hε₁] with k hcap ha
  let gk := scaleMetric c hc ((B.solution (ρ (L.limit.subseq k))).base.metric s)
  let A := riemannianClosedBallOf gk (m (L.limit.subseq k)) R
  have hsub : A ⊆ F.map k '' A₀ := by
    apply Subset.trans _ hcap.2
    intro y hy
    have hmark : F.map k P.basepoint = m (L.limit.subseq k) := F.basepoint_map k
    rw [hmark]
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr (by linarith))
  have hsrc : A ⊆ (F.partialDiffeomorph k).target := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hsub hy
    exact (F.partialDiffeomorph k).map_source (hcap.1 hz)
  have hsrc' : A ⊆ (L.closedToSteady k).source := fun z hz => ⟨hsrc hz,mem_univ _⟩
  obtain ⟨T⟩ := ha.2 A₀ hi
  let T' := T.mono hsub le_rfl hε₁
  refine ⟨hsrc',⟨{
    eps_pos := hε
    eps_lt_one := hε₁
    smoothOn := (L.closedToSteady k).contMDiffOn_toFun.mono hsrc'
    pullback := T'.pullback
    c0_small := T'.c0_small
    cov_deriv_small := T'.cov_deriv_small
    pullback_apply := ?_ }⟩⟩
  intro y hy v
  refine (T'.pullback_apply y hy v).trans ?_
  change P.metric.inner _ _ _ = _
  rw [← he]
  refine (localPullMetric_inner (scaleMetric c hc g) L.identification
    L.identification.isLocalDiffeomorph _ _ _).trans ?_
  have hder := mfderiv_comp y (L.identification.mdifferentiable (by decide) _)
    ((F.partialDiffeomorph k).symm.mdifferentiableAt (by decide) (hsrc hy))
  change _ = (scaleMetric c hc g).inner _
    (mfderiv I₄ I₄ (L.identification ∘ (F.partialDiffeomorph k).symm) y _)
    (mfderiv I₄ I₄ (L.identification ∘ (F.partialDiffeomorph k).symm) y _)
  exact congrArg₂ (fun v w => (scaleMetric c hc g).inner _ v w) (DFunLike.congr_fun hder _).symm
    (DFunLike.congr_fun hder _).symm

/-- On any fixed-radius closed stage ball, the inverse comparison map exists and
its pullback of the physical steady metric differs from the actual closed metric by
at most the prescribed error through any prescribed covariant derivative order. -/
theorem eventually_closedBall_inverse_approximation (R : ℝ) (hR : 0 ≤ R) (p : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ k in atTop,
      let gk := (B.solution (ρ (L.limit.subseq k))).base.metric s
      let A := riemannianClosedBallOf gk (m (L.limit.subseq k)) R
      A ⊆ (L.closedToSteady k).source ∧
        Nonempty (MapMetricApproximationOn A ε p (L.closedToSteady k) gk g) := by
  have h₁ {X : Type u} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [IsManifold I₄ ∞ X]
      (h : SmoothRiemannianMetric I₄ X) : scaleMetric 1 one_pos h = h :=
    SmoothRiemannianMetric.ext_inner fun _ _ _ => by rw [scaleMetric_one]
  simpa only [h₁] using
    L.eventually_scaled_closedBall_inverse_approximation 1 zero_lt_one R hR p hε hε₁

end MarkedSpatialLimit
end BryantBlueprint.FirstBlowupSlab

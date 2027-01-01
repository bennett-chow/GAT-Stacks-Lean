/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSpatialCompactness
import RicciFlow.Geometry.Metric.PointedCompactIdentification
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ForwardDistance

/-! # Identification of the smooth first spatial limit with the prescribed steady manifold -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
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

/-- A complete four-dimensional smooth compactness limit whose original bounded balls
are tracked in the common metric slice of a connected four-manifold is globally and
smoothly isometric to that manifold. Its marked point has the prescribed image. -/
theorem identify_spatial_compact_limit
    (ρ : ℕ → ℕ) (s : ℝ) (m : ℕ → S.Space) (D : MetricCompactLimit (B.spatialSequence ρ s m))
    (href : ∀ k, (D.convergence.metrics.domain k).referenceMetric =
      (D.convergence.metrics.domain k).limitMetric) (hconn : ConnectedSpace D.limit.M)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric I₄ M)
    {Z : Type*} [MetricSpace Z] (e : M → Z) (j : ℕ → S.Space → Z) (p₀ : M)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g x y)
    (hj : ∀ n x y, edist (j n x) (j n y) = riemannianEDistOf (B.metric (ρ n) s) x y)
    (hm : Tendsto (fun n => j n (m n)) atTop (𝓝 (e p₀)))
    (hcap : ∀ R > 0, ∃ K : Set M, IsCompact K ∧ K.Nonempty ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (B.metric (ρ n) s) (m n) R,
        j n x ∈ thickening ε (e '' K)) :
    ∃ E : D.limit.M ≃ₘ⟮I₄,I₄⟯ M, E D.limit.basepoint = p₀ ∧
      localPullMetric g E E.isLocalDiffeomorph = D.limit.metric ∧
      ∀ x, Tendsto (fun k => j (D.subseq k) (D.maps.map k x))
        (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
        (𝓝 (e (E x))) := by
  classical
  let : TopologicalSpace.MetrizableSpace D.limit.M := Manifold.metrizableSpace I₄ D.limit.M
  let : T3Space D.limit.M := inferInstance
  let : PseudoMetricSpace D.limit.M := D.limit.metric.toPseudoMetricSpace
  let : MetricSpace D.limit.M := MetricSpace.ofT0PseudoMetricSpace D.limit.M
  let : CompleteSpace D.limit.M := D.limit_complete
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have hei : Isometry e := he
  let f (k : ℕ) (x : D.limit.M) := j (D.subseq k) (D.maps.map k x)
  have hd (x y : D.limit.M) : Tendsto (fun k => dist (f k x) (f k y)) atTop (𝓝 (dist x y)) := by
    have hh := tendsto_pointed_map_distance D.convergence.metrics href D.limit_complete x y
    have hdist (k : ℕ) : dist (f k x) (f k y) =
        (riemannianEDistOf (B.metric (ρ (D.subseq k)) s) (D.maps.map k x)
          (D.maps.map k y)).toReal :=
      (dist_edist _ _).trans (congrArg ENNReal.toReal (hj _ _ _))
    simp_rw [hdist]
    exact hh
  have hcompact (x : D.limit.M) : ∃ K : Set M, IsCompact K ∧ K.Nonempty ∧
      ∀ ε > 0, ∀ᶠ k in atTop, f k x ∈ thickening ε (e '' K) := by
    obtain ⟨R,hR,him⟩ := D.maps.exists_eventually_image_compact_subset_ball D.convergence.metrics
      href D.limit_complete (isCompact_singleton (x := x))
    obtain ⟨K,hK,hne,hnear⟩ := hcap R hR
    refine ⟨K,hK,hne,?_⟩
    intro ε hε
    filter_upwards [him,D.strictMono.tendsto_atTop.eventually (hnear ε hε)] with k hk hk'
    exact hk' _ (hk.2 ⟨x,mem_singleton _,rfl⟩)
  obtain ⟨F,hF,hconv⟩ := exists_isometry_of_pointwise_distance_and_compact_capture hei hd hcompact
  have hloc : ∀ x ∈ (univ : Set D.limit.M), ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf g (F a) (F b) = riemannianEDistOf D.limit.metric a b :=
    fun _ _ => ⟨univ,univ_mem,fun a _ b _ => hF a b⟩
  have hlocal := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
    (isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq D.limit.metric g rfl isOpen_univ hloc)
  have hclosed : IsClopen (range F) := ⟨hF.isClosedEmbedding.isClosed_range,hlocal.isOpen_range⟩
  have hsur : Function.Surjective F :=
    range_eq_univ.mp (hclosed.eq_univ ⟨F D.limit.basepoint,D.limit.basepoint,rfl⟩)
  let E := hlocal.diffeomorphOfBijective ⟨hF.injective,hsur⟩
  have hmark : F D.limit.basepoint = p₀ := by
    apply hei.injective
    have ht := (hm.comp D.strictMono.tendsto_atTop).mono_left (Ultrafilter.of_le atTop)
    apply tendsto_nhds_unique (hconv D.limit.basepoint)
    apply ht.congr
    exact fun k => congrArg (j (D.subseq k)) (D.maps.basepoint_map k).symm
  refine ⟨E,hmark,?_,hconv⟩
  ext x v w
  exact (localPullMetric_inner g E E.isLocalDiffeomorph x v w).trans
    ((contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq D.limit.metric g
      hloc).2 x (mem_univ _) v w)

end BryantBlueprint.FirstBlowupSlab

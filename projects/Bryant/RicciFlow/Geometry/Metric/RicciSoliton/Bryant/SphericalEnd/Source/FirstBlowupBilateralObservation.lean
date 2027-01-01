/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPhysicalEmbeddings

/-! # Two-sided transfer of a compact observation in a genuine first-blowup marking -/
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


/-- A predicate on corresponding closed and steady labels which holds locally
uniformly on the pointed limit holds on every prescribed closed physical ball.
It also holds on each prescribed compact subset of the steady manifold through
the forward maps, with no new choice of comparison. -/
theorem eventually_steady_and_closed_observation (θ : ℕ → ℕ) (hθ : StrictMono θ)
    (G : ℕ → S.Space → M → Prop)
    (hG : ∀ K : Set L.limit.limit.M, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K,
      G n (L.limit.maps.map (θ n) z) (L.identification z))
    {R : ℝ} (hR : 0 ≤ R) (A : Set M) (hA : IsCompact A) :
    ∀ᶠ n in atTop,
      (∀ x ∈ riemannianClosedBallOf (B.metric (ρ (L.limit.subseq (θ n))) s)
          (m (L.limit.subseq (θ n))) R, x ∈ (L.closedToSteady (θ n)).source ∧
        G n x (L.closedToSteady (θ n) x)) ∧
      (∀ y ∈ A, y ∈ (L.closedToSteady (θ n)).target ∧
        G n ((L.closedToSteady (θ n)).symm y) y) := by
  let P := L.limit.limit
  let F := L.limit.maps
  let C := L.limit.convergence.metrics
  let K := riemannianClosedBallOf P.metric P.basepoint (2*(R+1)+1)
  let U := L.identification.symm '' A
  have hU : IsCompact U := hA.image L.identification.symm.continuous
  have hcomp : RiemannianMetricComplete P.metric := ⟨L.limit.limit_complete⟩
  have href (k : ℕ) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    rw [show C.domain k = canonicalSourceData F k from L.canonical k]
    rfl
  obtain ⟨i,hi⟩ := F.source_subset hU
  have hsrc := hθ.tendsto_atTop.eventually (eventually_ge_atTop i)
  have cap := F.eventually_ball_subset_image_closed_ball C href L.limit.limit_complete
    P.basepoint (A := R+1) (R := 2*(R+1)+1) (L := 2) (by norm_num) (by linarith)
  filter_upwards [hθ.tendsto_atTop.eventually cap,hG K (hcomp.closedEBall_isCompact _ _),
    hG U hU,hsrc] with n hn hK hA' hi'
  constructor
  · intro x hx
    have hmark : F.map (θ n) P.basepoint = m (L.limit.subseq (θ n)) := F.basepoint_map _
    have hmem : x ∈ riemannianBallOf (B.metric (ρ (L.limit.subseq (θ n))) s)
        (F.map (θ n) P.basepoint) (R+1) := by
      rw [hmark]
      exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr (lt_add_one R))
    obtain ⟨z,hz,rfl⟩ := hn.2 hmem
    have hzs := hn.1 hz
    refine ⟨⟨(F.partialDiffeomorph (θ n)).map_source hzs,mem_univ _⟩,?_⟩
    have heq : L.closedToSteady (θ n) (F.map (θ n) z) = L.identification z :=
      congrArg L.identification ((F.partialDiffeomorph (θ n)).left_inv hzs)
    rw [heq]
    exact hK z hz
  · intro y hy
    have hz : L.identification.symm y ∈ U := ⟨y,hy,rfl⟩
    refine ⟨⟨mem_univ _,hi _ hi' hz⟩,?_⟩
    have hg := hA' _ hz
    rw [L.identification.apply_symm_apply] at hg
    exact hg

end MarkedSpatialLimit
end BryantBlueprint.FirstBlowupSlab

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSpatialIdentification
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSequentialAlignment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSliceCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRetainedBall

/-! # Marked smooth spatial compactness on the physical steady manifold -/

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

/-- A genuine smooth pointed compactness limit of original closed metrics, marked
by a pointed global isometry from its limiting tensor to the given steady metric. -/
structure MarkedSpatialLimit (ρ : ℕ → ℕ) (s : ℝ) (m : ℕ → S.Space)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I₄ M) (x : M) where
  limit : MetricCompactLimit (B.spatialSequence ρ s m)
  canonical : ∀ k, limit.convergence.metrics.domain k =
    CanonicalMetricCompactness.canonicalSourceData limit.maps k
  identification : limit.limit.M ≃ₘ⟮I₄,I₄⟯ M
  marked : identification limit.limit.basepoint = x
  metric : localPullMetric g identification identification.isLocalDiffeomorph = limit.limit.metric

end BryantBlueprint.FirstBlowupSlab

namespace BryantBlueprint.SmoothCylindricalModel
attribute [local instance] PointedRiemannianManifold.topology
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hdom : Iio (0 : ℝ) ⊆ P.times)
    (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

include H he in
/-- Proper spatial metric approximation at a retained time, together with the
actual positive original radii, gives a marked global smooth compactness limit. -/
theorem exists_markedSpatialLimit_with_sequential_alignment
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    (ρ : ℕ → ℕ) (s : Ioc a b) (hs : (s : ℝ) < b) (x₀ : M)
    {Z : Type*} [MetricSpace Z] (j₀ : (Q).flow.Slice s → Z) (hj₀ : Isometry j₀)
    (j : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (ρ n))).flow.Slice s → Z) (hj : ∀ n, Isometry (j n))
    (m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (ρ n))).flow.Slice s)
    (hm : Tendsto (fun n => j n (m n)) atTop
      (𝓝 (j₀ (strictPastSliceEquiv hdom e hb q hW hT s hs x₀))))
    (hball : ∀ R : ℝ, 0 ≤ R →
      (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
        ENNReal.ofReal r < curvatureRadius (B.solution (ρ n)) ξ.val s) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
        ∃ z ∈ closedBall (strictPastSliceEquiv hdom e hb q hW hT s hs x₀) (R + 2),
          dist (j n ξ) (j₀ z) < ε) :
    ∃ L : B.MarkedSpatialLimit ρ s (fun n => (m n).val) g x₀,
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ (x : L.limit.limit.M) (xs : ℕ → L.limit.limit.M), Tendsto xs atTop (𝓝 x) →
          Tendsto (fun k => j (L.limit.subseq (θ (κ k)))
            (B.stageSlicePoint (ρ (L.limit.subseq (θ (κ k)))) s hs
              (L.limit.maps.map (θ (κ k)) (xs k)))) atTop
            (𝓝 (j₀ (strictPastSliceEquiv hdom e hb q hW hT s hs (L.identification x)))) := by
  let : ConnectedSpace M := H.connected
  let E := strictPastSliceEquiv hdom e hb q hW hT s hs
  let p₀ (n : ℕ) := (m n).val
  let F₀ := j₀ ∘ E
  let F (n : ℕ) := j n ∘ B.stageSlicePoint (ρ n) s hs
  obtain ⟨D,hcanon,href,hconn⟩ := B.exists_spatial_compact_limit_of_ball_radii ρ s p₀ (by
    intro R hR
    obtain ⟨r,hr,ha⟩ := (hball R hR.le).1
    exact ⟨r,hr,ha.mono (fun n hn x hx => hn _ ((B.stageSlicePoint_mem_closedBall hs
      (m n) hR.le x).mpr hx))⟩)
  let : ProperSpace ((Q).flow.Slice s) := H.firstBlowup_limit_properSpace hdom e he hb q hW hT s
  obtain ⟨Φ,hmark,hmetric,hΦ⟩ := B.identify_spatial_compact_limit ρ s p₀ D href hconn g F₀ F x₀
    (fun x y => (hj₀ _ _).trans (strictPastSliceEquiv_edist hdom e he hb q hW hT s hs x y))
    (fun n x y => (hj n _ _).trans rfl) (by
      apply hm.congr
      intro n
      exact congrArg (j n) (Subtype.ext rfl)) (by
        intro R hR
        let L := closedBall (E x₀) (R + 2)
        have hL := (isCompact_closedBall (E x₀) (R + 2)).image
          (continuous_strictPastSliceEquiv_symm hdom e hb q hW hT s hs)
        have hbase : E x₀ ∈ L := mem_closedBall_self (by linarith)
        refine ⟨E.symm '' L,hL,⟨_,⟨E x₀,hbase,rfl⟩⟩,?_⟩
        intro ε hε
        filter_upwards [(hball R hR.le).2 ε hε] with n hn
        intro x hx
        obtain ⟨z,hz,hd⟩ := hn _ ((B.stageSlicePoint_mem_closedBall hs (m n) hR.le x).mpr hx)
        refine mem_thickening_iff.mpr ⟨j₀ z,⟨E.symm z,⟨z,hz,rfl⟩,?_⟩,hd⟩
        exact congrArg j₀ (E.apply_symm_apply z))
  let L : B.MarkedSpatialLimit ρ s p₀ g x₀ := ⟨D, hcanon, Φ, hmark, hmetric⟩
  refine ⟨L, ?_⟩
  exact B.exists_subseq_spatial_map_alignment ρ s p₀ D href hconn F (F₀ ∘ Φ)
    (fun n x y => (hj n _ _).trans rfl) hΦ

include H he in
/-- Proper spatial metric approximation at a retained time, together with the
actual positive original radii, gives a marked global smooth compactness limit. -/
theorem nonempty_markedSpatialLimit_of_ball_control
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    (ρ : ℕ → ℕ) (s : Ioc a b) (hs : (s : ℝ) < b) (x₀ : M)
    {Z : Type*} [MetricSpace Z] (j₀ : (Q).flow.Slice s → Z) (hj₀ : Isometry j₀)
    (j : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (ρ n))).flow.Slice s → Z) (hj : ∀ n, Isometry (j n))
    (m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (ρ n))).flow.Slice s)
    (hm : Tendsto (fun n => j n (m n)) atTop
      (𝓝 (j₀ (strictPastSliceEquiv hdom e hb q hW hT s hs x₀))))
    (hball : ∀ R : ℝ, 0 ≤ R →
      (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
        ENNReal.ofReal r < curvatureRadius (B.solution (ρ n)) ξ.val s) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
        ∃ z ∈ closedBall (strictPastSliceEquiv hdom e hb q hW hT s hs x₀) (R + 2),
          dist (j n ξ) (j₀ z) < ε) :
    Nonempty (B.MarkedSpatialLimit ρ s (fun n => (m n).val) g x₀) := by
  obtain ⟨L, _⟩ := H.exists_markedSpatialLimit_with_sequential_alignment hdom e he hb q hW hT
    ρ s hs x₀ j₀ hj₀ j hj m hm hball
  exact ⟨L⟩

end BryantBlueprint.SmoothCylindricalModel

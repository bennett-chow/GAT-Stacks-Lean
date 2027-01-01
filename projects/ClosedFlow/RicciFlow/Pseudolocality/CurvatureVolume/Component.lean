/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Statements
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Exact curvature, balls and volume on the basepoint component -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance componentSigmaCompact (p : M) :
    SigmaCompactSpace (connectedComponentOpen (I := I) p) :=
  (isClosed_connectedComponent (x := p)).sigmaCompactSpace

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The full curvature norm, not its square, is unchanged on an open subtype. -/
theorem curvatureNorm_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (x : U) :
    curvatureNorm (g.restrictOpen U) x = curvatureNorm g (x : M) := by
  have hsec : metricRm04 (I := I) (M := U) (g.restrictOpen U) x =
      metricRm04 (I := I) (M := M) g (x : M) := by
    ext slots
    have h := metricRm04_restrictOpen_eval g U x slots
    simp only [mfderiv_subtype_val_apply] at h
    exact h
  unfold curvatureNorm
  change Real.sqrt (normSq0S (g.restrictOpen U) x 4 (metricRm04 (g.restrictOpen U) x)) =
    Real.sqrt (normSq0S g (x : M) 4 (metricRm04 g (x : M)))
  rw [normSq0S_restrictOpen_apply, hsec]

omit [SigmaCompactSpace M] in
/-- Component restriction preserves the exact ambient ball, via preimage. -/
theorem riemannianBallOf_restrict_component (g : SmoothRiemannianMetric I M)
    (p : M) (r : ℝ) :
    riemannianBallOf (g.restrictOpen (connectedComponentOpen (I := I) p))
      (connectedComponentPoint (I := I) p) r =
      (Subtype.val : connectedComponentOpen (I := I) p → M) ⁻¹' riemannianBallOf g p r := by
  ext x
  change riemannianEDistOf (g.restrictOpen _) (connectedComponentPoint (I := I) p) x <
    ENNReal.ofReal r ↔ riemannianEDistOf g p (x : M) < ENNReal.ofReal r
  rw [edistOf_restrictOpen_connCompOpen]
  rfl

/-- Actual volume on the component equals the ambient ball volume. -/
theorem volume_ball_restrict_component (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    riemannianVolumeMeasure I (connectedComponentOpen (I := I) p)
      (g.restrictOpen (connectedComponentOpen (I := I) p))
      (riemannianBallOf (g.restrictOpen (connectedComponentOpen (I := I) p))
        (connectedComponentPoint (I := I) p) r) =
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  rw [riemannianBallOf_restrict_component]
  apply riemannianVolumeMeasure_restrictOpen_preimage_of_subset
  · have hd : Continuous (fun y : M => riemannianEDistOf g p y) := by
      simpa only [riemannianEDistOf] using continuous_riemannianEDist g p
    exact (isOpen_lt hd continuous_const).measurableSet
  · exact edistOf_ball_subset_connCompOpen g p r

/-- Initial hypotheses restrict to the connected component without any loss. -/
theorem InitialCurvatureVolume.restrict_component
    {g : SmoothRiemannianMetric I M} {p : M} {r δ : ℝ}
    (h : InitialCurvatureVolume g p r δ) :
    InitialCurvatureVolume (g.restrictOpen (connectedComponentOpen (I := I) p))
      (connectedComponentPoint (I := I) p) r δ := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [curvatureNorm_restrictOpen]
    exact h.1 x (by rwa [riemannianBallOf_restrict_component] at hx)
  · rw [volume_ball_restrict_component]
    exact h.2

omit [SigmaCompactSpace M] in
/-- Moving-ball conclusions on the component recover all ambient points in
the requested ball. Finite-radius balls cannot enter another component. -/
theorem CurvatureVolumeEstimate.of_component
    {g : ℝ → SmoothRiemannianMetric I M} {p : M} {t₀ T r ε : ℝ}
    (h : CurvatureVolumeEstimate
      (fun t => (g t).restrictOpen (connectedComponentOpen (I := I) p))
      (connectedComponentPoint (I := I) p) t₀ T r ε) :
    CurvatureVolumeEstimate g p t₀ T r ε := by
  intro t ht x hx
  let y : connectedComponentOpen (I := I) p :=
    ⟨x, edistOf_ball_subset_connCompOpen (g t) p (ε * r) hx⟩
  have hy : y ∈ riemannianBallOf ((g t).restrictOpen (connectedComponentOpen (I := I) p))
      (connectedComponentPoint (I := I) p) (ε * r) := by
    rw [riemannianBallOf_restrict_component]
    exact hx
  simpa only [curvatureNorm_restrictOpen] using h t ht y hy

end RicciFlow.Pseudolocality

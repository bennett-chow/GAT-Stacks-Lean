/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferTransport

/-! # Positive chart mass forces geometric containment

A regular comparison chart of bounded intrinsic diameter must meet the retained
kernel set. First-exit capture then places the entire chart in the original
comparison image. No image-containment hypothesis for the chart is required.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [MeasurableSpace N]

/-- A positive-mass bounded-diameter regular chart lies inside the buffered
comparison image. This combines kernel mass retention with native metric
first-exit capture, rather than assuming that regular charts enter the image. -/
theorem positive_kernel_chart_subset_comparison_image
    (g : SmoothRiemannianMetric I M) (gbar : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (hc : RiemannianMetricComplete (I := I) g)
    (ν : Measure N) {K U : Set M} {C : Set N} {R : ℝ} {δ : ℝ≥0∞}
    (hR : 0 < R) (hsource : U ⊆ Φ.source)
    (hbuffer : ∀ p ∈ K, ∀ q ∉ U, ENNReal.ofReal (3 * R) < riemannianEDistOf g p q)
    (hlower : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner x v v ≤ 4 * gbar.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v))
    (hmass : δ < ν C) (htail : ν ((Φ : M → N) '' K)ᶜ ≤ δ)
    (hdiam : ∀ y ∈ C, ∀ z ∈ C, riemannianEDistOf gbar y z ≤ ENNReal.ofReal R) :
    C ⊆ (Φ : M → N) '' U := by
  obtain ⟨y, hyC, p, hpK, rfl⟩ := nonempty_inter_of_kernel_mass ν hmass htail
  have hcap := approximation_ball_captured_by_kernel_buffer g gbar Φ hc hR
    hsource hbuffer hlower hpK
  intro z hz
  exact hcap (hdiam (Φ p) hyC z hz)

end RicciFlow.VolumeDichotomy

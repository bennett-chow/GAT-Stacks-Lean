/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CrossModelBallCapture

/-! # First-exit transport of the geometric kernel buffer

A local quadratic comparison on the supplied compact domain captures actual
balls and short smooth paths in the approximating metric. No global distance
comparison or prior containment of regular charts is assumed.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem source_ball_in_kernel_buffer
    (g : SmoothRiemannianMetric I M) {K U : Set M} {R : ℝ}
    (hbuffer : ∀ p ∈ K, ∀ q ∉ U, ENNReal.ofReal (3 * R) < riemannianEDistOf g p q)
    {p : M} (hp : p ∈ K) : riemannianClosedBallOf g p (3 * R) ⊆ U := by
  intro q hq
  by_contra hout
  exact (not_lt_of_ge hq) (hbuffer p hp q hout)

variable [NeZero (Module.finrank ℝ E)]

/-- A distance buffer in the original metric and a local factor-four
quadratic comparison force radius-R balls in the approximation to lie in the
comparison image. The proof invokes the pinned first-exit ball-capture theorem. -/
theorem approximation_ball_captured_by_kernel_buffer
    (g : SmoothRiemannianMetric I M) (gbar : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (hc : RiemannianMetricComplete (I := I) g)
    {K U : Set M} {R : ℝ} (hR : 0 < R) (hsource : U ⊆ Φ.source)
    (hbuffer : ∀ p ∈ K, ∀ q ∉ U, ENNReal.ofReal (3 * R) < riemannianEDistOf g p q)
    (hlower : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner x v v ≤ 4 * gbar.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v))
    {p : M} (hp : p ∈ K) :
    riemannianClosedBallOf gbar (Φ p) R ⊆ (Φ : M → N) '' U := by
  have hb := source_ball_in_kernel_buffer g hbuffer hp
  have hcpt := hc.closedEBall_isCompact p (3 * R)
  have hcap := closedBall_subset_image_of_metric_lower_crossModel g gbar Φ p
    (R := 3 * R) (L := 2) (r := R) (by positivity) (by norm_num) (by linarith)
    hcpt (hb.trans hsource) (fun y hy v => by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hlower y (hb hy) v)
  exact hcap.trans (image_mono hb)

/-- Actual short smooth chart paths starting in the retained high-mass set
stay in the comparison image. This is the regular-chart containment step. -/
theorem approximation_short_curve_stays_in_kernel_buffer
    (g : SmoothRiemannianMetric I M) (gbar : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (hc : RiemannianMetricComplete (I := I) g)
    {K U : Set M} {R : ℝ} (hR : 0 < R) (hsource : U ⊆ Φ.source)
    (hbuffer : ∀ p ∈ K, ∀ q ∉ U, ENNReal.ofReal (3 * R) < riemannianEDistOf g p q)
    (hlower : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner x v v ≤ 4 * gbar.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v))
    {p : M} (hp : p ∈ K) {γ : ℝ → N} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ (Icc a b)) (hstart : γ a = Φ p)
    (hlen : metricPathELength gbar γ a b ≤ ENNReal.ofReal R) :
    ∀ s ∈ Icc a b, γ s ∈ (Φ : M → N) '' U := by
  have hb := source_ball_in_kernel_buffer g hbuffer hp
  have hcpt := hc.closedEBall_isCompact p (3 * R)
  have hlt : metricPathELength gbar γ a b < ENNReal.ofReal (3 * R / 2) :=
    hlen.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hcap := short_curve_mem_image_of_metric_lower_crossModel g gbar Φ p
    (R := 3 * R) (L := 2) (by positivity) (by norm_num) hcpt (hb.trans hsource)
    (fun y hy v => by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hlower y (hb hy) v) hγ hstart hlt
  intro s hs
  exact image_mono hb (hcap s hs)

end RicciFlow.VolumeDichotomy

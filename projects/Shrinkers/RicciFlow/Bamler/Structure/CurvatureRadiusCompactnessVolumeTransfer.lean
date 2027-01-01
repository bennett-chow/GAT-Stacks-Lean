/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

/-! # Ball-volume transfer through an actual smooth comparison chart

A compact individual ball in the chart domain captures a smaller target ball.
The upper quadratic metric comparison then bounds the target volume by the
volume of this domain ball. This is the direction needed to transfer the
original-flow volume floors in Bamler III, `Lem_tdrrm_h`, to a limiting regular
slice; the actual limiting chart and regular-slice volume identification remain
separate dependencies. Compactness of a whole set of centers is not assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PartialDiffeomorph
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens N) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens N) : BorelSpace U := ⟨rfl⟩

/-- A two-sided quadratic metric comparison on a compact chart-domain ball
bounds the volume of a captured target ball. Only the individual domain ball
is assumed compact; no completeness or global properness is required. -/
theorem volume_ball_le_mul_volume_closedBall_of_metric_bounds
    (h : SmoothRiemannianMetric J N) (g : SmoothRiemannianMetric I M)
    (F : PartialDiffeomorph J I N M ∞) (p : N)
    {R L Q : ℝ} (hR : 0 < R) (hL : 0 < L) (hQ : 0 < Q)
    (hcpt : IsCompact (riemannianClosedBallOf h p R))
    (hsource : riemannianClosedBallOf h p R ⊆ F.source)
    (hlower : ∀ y ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace J y,
      h.inner y v v ≤ L ^ 2 * g.inner (F y)
        (mfderiv J I (F : N → M) y v) (mfderiv J I (F : N → M) y v))
    (hupper : ∀ y ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace J y,
      g.inner (F y) (mfderiv J I (F : N → M) y v)
        (mfderiv J I (F : N → M) y v) ≤ Q * h.inner y v v) :
    riemannianVolumeMeasure I M g (riemannianBallOf g (F p) (R / L)) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E')) *
        riemannianVolumeMeasure J N h (riemannianClosedBallOf h p R) := by
  let B := riemannianClosedBallOf h p R
  have hB : MeasurableSet B := hcpt.isClosed.measurableSet
  let U : TopologicalSpace.Opens N := ⟨F.source, F.open_source⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J U.isOpen)
  let f : U → M := fun x => F x
  have hf : IsLocalDiffeomorph J I ∞ f :=
    isLocalDiffeomorph_restrict_open U (fun x => F.isLocalDiffeomorphAt J I ∞ x.property)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hx := F.left_inv' x.property
    have hy := F.left_inv' y.property
    exact hx.symm.trans ((congrArg (F.symm : M → N) hxy).trans hy)
  let q := localPullMetric g f hf
  have hpre : MeasurableSet ((Subtype.val : U → N) ⁻¹' B) :=
    continuous_subtype_val.measurable hB
  have hmetric (x : U) (v w : TangentSpace J x) :
      q.inner x v w = g.inner (f x) (mfderiv J I f x v) (mfderiv J I f x w) :=
    localPullMetric_inner g f hf x v w
  have hcomparison (x : U) (hx : x.val ∈ B) (v : TangentSpace J x) :
      q.inner x v v ≤ Q * (h.restrictOpen U).inner x v v := by
    have hd : mfderiv J I f x v =
        mfderiv J I (F : N → M) x (mfderiv J J (Subtype.val : U → N) x v) :=
      mfderiv_comp_apply x ((F.isLocalDiffeomorphAt J I ∞ x.property).mdifferentiableAt
        (by simp)) (hasMFDerivAt_subtype_val (I := J) U x).mdifferentiableAt v
    rw [hmetric, hd, mfderiv_subtype_val]
    exact hupper x hx v
  have hvol := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    q g f hf hinj hmetric hpre
  have himage : f '' ((Subtype.val : U → N) ⁻¹' B) = (F : N → M) '' B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsource hx⟩, hx, rfl⟩
  rw [himage] at hvol
  have hmeasure := volumeMeasure_restrict_le (h.restrictOpen U) q hQ hpre hcomparison
  have hbound := Measure.le_iff.mp hmeasure _ hpre
  simp only [Measure.restrict_apply_self, Measure.smul_apply, smul_eq_mul] at hbound
  rw [hvol, riemannianVolumeMeasure_restrictOpen_preimage_of_subset h U hB hsource]
    at hbound
  exact (measure_mono (ball_subset_image_closedBall_of_metric_lower
    h g F p hR hL hcpt hsource hlower)).trans hbound

end DifferentialGeometry.PartialDiffeomorph

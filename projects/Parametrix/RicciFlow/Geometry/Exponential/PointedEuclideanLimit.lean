/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.EuclideanInjectivity
import RicciFlow.Geometry.Metric.Convergence.ModelCoefficients
import RicciFlow.Geometry.Metric.Convergence.PointedCoordinates
import DifferentialGeometry.Geometry.Metric.Pullback.ProductReal

/-! # Canonical pointed Euclidean limits force unbounded base injectivity -/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Exponential
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- For a canonical pointed smooth limit with a global pointed Euclidean metric
identification, the actual approximating base injectivity eventually exceeds
every fixed positive L. The same source subsequence is retained. -/
theorem eventually_injectivity_gt_of_pointed_euclidean_limit
    {X : PointedRiemannianSeq.{u} I} {P : PointedRiemannianManifold.{u} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    (e : E ≃ₘ⟮𝓘(ℝ, E), I⟯ P.M) (he0 : e 0 = P.basepoint)
    (hemetric : Diffeomorph.pullbackMetricCross P.metric e = euclideanMetric)
    {L : ℝ} (hL : 0 < L) :
    ∀ᶠ i in atTop, ENNReal.ofReal L < intrinsicInjectivityRadiusOf
      (X.obj (f i)).metric (hcomplete (f i)) (X.obj (f i)).basepoint := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let R : ℝ := 20 * (L + 1)
  have hR : 0 < R := by dsimp [R]; linarith
  let U : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  obtain ⟨N, hN⟩ := F.source_subset ((isCompact_closedBall (0 : E) R).image e.continuous)
  have hsrc (i : ℕ) : e '' (U : Set E) ⊆ F.source (i + N) :=
    (image_mono Metric.ball_subset_closedBall).trans (hN (i + N) (by omega))
  let Φ (i : ℕ) := e.toPartialDiffeomorph.trans (F.partialDiffeomorph (i + N))
  have hΦsrc (i : ℕ) : Metric.ball (0 : E) R ⊆ (Φ i).source := by
    intro x hx
    exact ⟨mem_univ _, hsrc i ⟨x, hx, rfl⟩⟩
  have hΦ0 (i : ℕ) : Φ i 0 = (X.obj (f (i + N))).basepoint := by
    change F.partialDiffeomorph (i + N) (e 0) = _
    rw [he0]
    exact F.basepoint_map (i + N)
  let c (i : ℕ) : NormalBallChart (I := I) (X.obj (f (i + N))).basepoint :=
    NormalBallChart.ofHigher hR (Φ i) (hΦsrc i) (hΦ0 i)
  let G (i : ℕ) : SmoothRiemannianMetric 𝓘(ℝ, E) U :=
    (c i).localMetric (X.obj (f (i + N))).metric
  have hGcoeff (i : ℕ) (x : U) (v w : E) : (G i).inner x v w =
      (c i).metric (X.obj (f (i + N))).metric x v w := by
    exact NormalBallChart.localMetric_inner _ (c i) x v w
  have hGmetric (i : ℕ) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
      (G i).inner x v w = (X.obj (f (i + N))).metric.inner (F.map (i + N) (e x))
        (mfderiv 𝓘(ℝ, E) I (fun y : U => F.map (i + N) (e y)) x v)
        (mfderiv 𝓘(ℝ, E) I (fun y : U => F.map (i + N) (e y)) x w) := by
    refine (hGcoeff i x v w).trans ?_
    refine (NormalBallChart.metric_apply (X.obj (f (i + N))).metric (c i) x v w).trans ?_
    have hd : mfderiv 𝓘(ℝ, E) I (fun y : U => F.map (i + N) (e y)) x =
        mfderiv 𝓘(ℝ, E) I (fun y : E => F.map (i + N) (e y)) (x : E) :=
      DifferentialGeometry.mfderiv_restrict_open (I := 𝓘(ℝ, E)) (J := I)
        (fun y : E => F.map (i + N) (e y)) U x
    rw [hd]
    rfl
  have hG := RicciFlow.Geometry.Metric.metric_convergence_of_fixed_pointed_pullback
    F C hcanonical e U N hsrc G hGmetric
  rw [hemetric] at hG
  have hcoef := RicciFlow.Geometry.Metric.coefficients_convergence_of_metric_convergence U
    ⟨0, by exact Metric.mem_ball_self hR⟩ G (euclideanMetric.restrictOpen U)
    (euclideanMetric.restrictOpen U)
    (fun i => (c i).metric (X.obj (f (i + N))).metric)
    (fun _ => innerSL ℝ (E := E))
    (fun i => NormalBallChart.metric_cont_diff_on _ (c i) Metric.isOpen_ball (c i).smooth_to)
    contDiffOn_const hGcoeff
    (fun x v w => by rfl) hG
  have hinj := eventually_intrinsicInjectivityRadiusOf_gt_of_euclidean_coordinates
    (fun i => (X.obj (f (i + N))).M) (fun i => (X.obj (f (i + N))).metric)
    (fun i => hcomplete (f (i + N))) (fun i => (X.obj (f (i + N))).basepoint)
    c hL (fun _ => rfl) hcoef
  let j : ℕ → ℝ≥0∞ := fun i => intrinsicInjectivityRadiusOf
    (X.obj (f i)).metric (hcomplete (f i)) (X.obj (f i)).basepoint
  have hinj' : ∀ᶠ i in atTop, ENNReal.ofReal L < j (i + N) := hinj.mono fun _ h => h.2
  obtain ⟨n, hn⟩ := eventually_atTop.mp hinj'
  refine eventually_atTop.mpr ⟨n + N, fun i hi => ?_⟩
  have h := hn (i - N) (by omega)
  have heq : i - N + N = i := Nat.sub_add_cancel (by omega)
  rw [heq] at h
  exact h

/-- A global Euclidean metric identification need not initially preserve the
basepoint: an exact Euclidean translation supplies the pointed identification. -/
theorem eventually_injectivity_gt_of_euclidean_limit
    {X : PointedRiemannianSeq.{u} I} {P : PointedRiemannianManifold.{u} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    (Ψ : P.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hΨ : Diffeomorph.pullbackMetricCross euclideanMetric Ψ = P.metric)
    {L : ℝ} (hL : 0 < L) :
    ∀ᶠ i in atTop, ENNReal.ofReal L < intrinsicInjectivityRadiusOf
      (X.obj (f i)).metric (hcomplete (f i)) (X.obj (f i)).basepoint := by
  let A := DifferentialGeometry.Topology.translateDiffeomorph (Ψ P.basepoint)
  let e := A.trans Ψ.symm
  have he0 : e 0 = P.basepoint := by
    change Ψ.symm (0 + Ψ P.basepoint) = P.basepoint
    rw [zero_add, Ψ.symm_apply_apply]
  have hemetric : Diffeomorph.pullbackMetricCross P.metric e = euclideanMetric := by
    rw [← Diffeomorph.pullbackMetricCross_trans,
      Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hΨ,
      Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    exact Diffeomorph.pullbackMetric_euclidean_translation _
  exact eventually_injectivity_gt_of_pointed_euclidean_limit
    F C hcanonical hcomplete e he0 hemetric hL

/-- A canonical pointed limit of complete metrics with eventually bounded
base injectivity cannot have a globally Euclidean metric. -/
theorem not_euclidean_limit_of_eventually_injectivity_le
    {X : PointedRiemannianSeq.{u} I} {P : PointedRiemannianManifold.{u} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric) {B : ℝ}
    (hbound : ∀ᶠ i in atTop, intrinsicInjectivityRadiusOf
      (X.obj (f i)).metric (hcomplete (f i)) (X.obj (f i)).basepoint ≤ ENNReal.ofReal B) :
    ¬ ∃ Ψ : P.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Ψ = P.metric := by
  rintro ⟨Ψ, hΨ⟩
  have hg := eventually_injectivity_gt_of_euclidean_limit F C hcanonical hcomplete Ψ hΨ
    (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
  obtain ⟨i, hi, hb⟩ := (hg.and hbound).exists
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_max_left B 1)))
    (hi.trans_le hb)

end RicciFlow.Geometry.Exponential

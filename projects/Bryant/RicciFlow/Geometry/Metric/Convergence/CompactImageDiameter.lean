/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

/-! # Uniform diameter of compact chart images under spatial smooth convergence -/
noncomputable section
open Set Filter Manifold DifferentialGeometry Bornology Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open scoped Topology ENNReal Manifold ContDiff
universe u v
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E H F H' W X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] [T2Space W] [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold J ∞ X]

/-- A compact set in a relatively compact connected chart region has uniformly
bounded ambient diameter after any smooth open immersion whose pullback metrics
converge on the region. Intrinsic paths used in the comparison stay in the region. -/
theorem eventually_image_diameter_le_of_compact_metric_convergence
    (g : SmoothRiemannianMetric I W) (gs : ℕ → SmoothRiemannianMetric I W)
    (h : ℕ → SmoothRiemannianMetric J X) (f : ℕ → W → X)
    (hC : MetricCInfConvergenceOnCompacts gs g g)
    (hF : ∀ᶠ n in atTop, ∃ hf : IsLocalDiffeomorph I J ∞ (f n),
      localPullMetric (h n) (f n) hf = gs n)
    (V : TopologicalSpace.Opens W) [PathConnectedSpace V] (hV : IsCompact (closure (V : Set W)))
    {L : Set V} (hL : IsCompact L) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ L, ∀ y ∈ L,
      riemannianEDistOf (h n) (f n x) (f n y) ≤ ENNReal.ofReal D := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace H W
  let gv : SmoothRiemannianMetric I V := g.restrictOpen V
  let : PseudoMetricSpace V := gv.toPseudoMetricSpace
  have hb := (Metric.isBounded_iff_ediam_ne_top.mp hL.isBounded)
  let D := (ediam L).toReal
  refine ⟨2*D,mul_nonneg (by norm_num) ENNReal.toReal_nonneg,?_⟩
  filter_upwards [eventually_atTop.mpr (hC _ hV 0 3 (by norm_num)),hF] with n hn hf
  obtain ⟨hf,hg⟩ := hf
  have hi := isLocalDiffeomorph_subtype_val (I := I) V
  let F := f n ∘ (Subtype.val : V → W)
  have hF' : IsLocalDiffeomorph I J ∞ F := fun z =>
    IsLocalDiffeomorphAt.comp (K := J) (M := V) (N := W) (P := X) (hi z) (hf z)
  have heq : localPullMetric (h n) F hF' = (gs n).restrictOpen V := by
    rw [← localPullMetric_comp (h n) (f n) Subtype.val hf hi hF',hg,
      localPullMetric_subtype_val]
  have hquad (x : V) (v : TangentSpace I x) :
      (h n).inner (F x) (mfderiv I J F x v) (mfderiv I J F x v) ≤ 4 * gv.inner x v v := by
    rw [← localPullMetric_inner (h n) F hF',heq]
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change _ ≤ 4 * (g.restrictOpen V).inner x v v
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    have hsmall := (derivNorm_le_sup hV le_rfl (gs n) g g (subset_closure x.2)).trans hn.le
    simpa only [show (1:ℝ)+3=4 by norm_num] using
      (inner_bounds_of_metricDerivNorm_le g (gs n) x hsmall _).2
  intro x hx y hy
  have hdist := edistOf_le_of_quad_of_localDiffeomorph gv (h n) F hF' (by norm_num) hquad x y
  have hxy : riemannianEDistOf gv x y ≤ ENNReal.ofReal D := by
    rw [ENNReal.ofReal_toReal hb]
    exact edist_le_ediam_of_mem hx hy
  rw [show Real.sqrt 4 = 2 by norm_num] at hdist
  exact hdist.trans ((mul_le_mul' le_rfl hxy).trans_eq (ENNReal.ofReal_mul (by norm_num)).symm)

end DifferentialGeometry.CheegerGromovCompactness

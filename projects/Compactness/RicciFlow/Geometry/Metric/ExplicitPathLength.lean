/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import RicciFlow.Analysis.Calculus.PiecewiseCurve

/-!
# Explicit metric path length and piecewise C1 distance bounds

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `riemannianPathELength` from private `metricPathLength`
in `Geometry/Metric/LocalMetricBallContainment.lean`; `riemannianPathELength_eq_pathELength` from
private `metricPathLength_eq_pathELength` in `Geometry/Metric/LocalMetricBallContainment.lean`;
`exists_riemannianPathELength_lt` from private `exists_metricPathLength_lt` in
`Geometry/Metric/LocalMetricBallContainment.lean`; `riemannianPathELength_le_of_quad` from private
`metricPathLength_le_of_quad` in `Geometry/Metric/LocalMetricBallContainment.lean`;
`continuous_riemannianEDistOf` from private `continuous_edistOf` in
`Geometry/Metric/LocalMetricBallContainment.lean`. Changes: renamed (`metricPathLength` to
`riemannianPathELength`, `continuous_edistOf` to `continuous_riemannianEDistOf`) and stated
publicly; otherwise taken over with minor edits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology BigOperators
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Extended integral of speed for an explicit metric and arbitrary model with corners.
Its interpretation as path length requires an admissible (for example piecewise C1) curve. -/
def riemannianPathELength
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo a b, ENNReal.ofReal (Real.sqrt
    (g.inner (gamma s)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma s 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma s 1)))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Exact identification with the canonical manifold path length. -/
theorem riemannianPathELength_eq_pathELength
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M) (a b : ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    riemannianPathELength g gamma a b = pathELength I gamma a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  unfold riemannianPathELength
  apply lintegral_congr
  intro s
  exact (tensor0SBundle_enorm_eq_riemannianBundle_enorm
    g (gamma s) (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma s 1)).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A distance bound produces a genuinely shorter C1 curve. -/
theorem exists_riemannianPathELength_lt
    (g : SmoothRiemannianMetric I M) (x y : M) (R : ℝ≥0∞)
    (hxy : riemannianEDistOf g x y < R) :
    ∃ gamma : ℝ → M, gamma 0 = x ∧ gamma 1 = y ∧
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧
      riemannianPathELength g gamma 0 1 < R := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist I x y < R at hxy
  obtain ⟨gamma, h0, h1, hgamma, hlen, _hflat0, _hflat1⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt
      hxy (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one
  refine ⟨gamma, h0, h1, hgamma, ?_⟩
  rwa [riemannianPathELength_eq_pathELength]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Additivity includes endpoints and allows corners. -/
theorem riemannianPathELength_add (g : SmoothRiemannianMetric I M)
    (gamma : ℝ → M) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    riemannianPathELength g gamma a b + riemannianPathELength g gamma b c =
      riemannianPathELength g gamma a c := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [riemannianPathELength_eq_pathELength]
  exact pathELength_add hab hbc

/-- Restricting the parameter interval cannot increase extended length. -/
theorem riemannianPathELength_mono (g : SmoothRiemannianMetric I M)
    (gamma : ℝ → M) {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    riemannianPathELength g gamma c d ≤ riemannianPathELength g gamma a b := by
  unfold riemannianPathELength
  exact lintegral_mono_set (Ioo_subset_Ioo hac hdb)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual distance is bounded by the length of every piecewise C1 curve. -/
theorem riemannianEDistOf_le_riemannianPathELength
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M) {a b : ℝ}
    (hgamma : PiecewiseContMDiffOn I 1 gamma a b) (hab : a ≤ b) :
    riemannianEDistOf g (gamma a) (gamma b) ≤ riemannianPathELength g gamma a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  revert hab
  induction hgamma with
  | of_contMDiffOn hgamma =>
    intro hab
    rw [riemannianPathELength_eq_pathELength]
    exact riemannianEDist_le_pathELength hgamma rfl rfl hab
  | @trans a b c hab hbc _ _ ihab ihbc =>
    intro _
    calc
      riemannianEDistOf g (gamma a) (gamma c) ≤
          riemannianEDistOf g (gamma a) (gamma b) + riemannianEDistOf g (gamma b) (gamma c) :=
        riemannianEDist_triangle
      _ ≤ riemannianPathELength g gamma a b + riemannianPathELength g gamma b c :=
        add_le_add (ihab hab.le) (ihbc hbc.le)
      _ = _ := riemannianPathELength_add g gamma hab.le hbc.le

/-- Local quadratic-form comparison gives the sharp square-root length factor. -/
theorem riemannianPathELength_le_of_quad
    (g h : SmoothRiemannianMetric I M) {Q : ℝ} (hQ : 0 < Q)
    (gamma : ℝ → M) (a b : ℝ)
    (hquad : ∀ s ∈ Ioo a b, ∀ v : TangentSpace I (gamma s),
      g.inner (gamma s) v v ≤ Q * h.inner (gamma s) v v) :
    riemannianPathELength g gamma a b ≤
      ENNReal.ofReal (Real.sqrt Q) * riemannianPathELength h gamma a b := by
  unfold riemannianPathELength
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  have hroot := Real.sqrt_le_sqrt
    (hquad s hs (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma s 1))
  rw [Real.sqrt_mul hQ.le] at hroot
  simpa only [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] using
    ENNReal.ofReal_le_ofReal hroot

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Continuity uses the explicit metric's compatible extended distance. -/
theorem continuous_riemannianEDistOf [RegularSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) :
    Continuous (fun q : M ↦ riemannianEDistOf g p q) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  change Continuous (fun q : M ↦ edist p q)
  exact continuous_const.edist continuous_id


end DifferentialGeometry

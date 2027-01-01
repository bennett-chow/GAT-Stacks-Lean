/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.HopfRinow.GeodesicSpeedBound
import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength

/-! The signed interval length of an affinely parametrized geodesic
scales linearly, giving metric bounds for its subsegments. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry
open DifferentialGeometry Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual arc length on any interval of a smooth affinely parametrized
geodesic scales by the interval length. -/
theorem geodesic_arcLength_eq_mul
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : Geodesic.IsGeodesic (I := I) g γ)
    (a b : ℝ) : Variation.arcLength (I := I) g γ a b =
      (b - a) * Variation.arcLength (I := I) g γ 0 1 := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hs (t : ℝ) := HopfRinow.isGeodesicOn_speedSq_const g (t₀ := t) (t₁ := 0)
    isOpen_univ (hgeo.isGeodesicOn univ) ((hγ.of_le (by simp)).contMDiffOn) (subset_univ _)
  have harc (c d : ℝ) : Variation.arcLength (I := I) g γ c d =
      (d - c) * Real.sqrt (g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) := by
    change (∫ t in c..d, Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) = _
    calc
      _ = ∫ _t in c..d, Real.sqrt (g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact congrArg Real.sqrt (hs t)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [harc a b, harc 0 1]
  simp only [sub_zero, one_mul]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A geodesic's actual unit-interval length controls every subsegment
in the original Riemannian metric. -/
theorem geodesic_riemannianEDist_le
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : Geodesic.IsGeodesic (I := I) g γ)
    {a b : ℝ} (hab : a ≤ b) :
    riemannianEDistOf g (γ a) (γ b) ≤
      ENNReal.ofReal ((b - a) * Variation.arcLength (I := I) g γ 0 1) := by
  have h := riemannianEDistOf_le_arcLength g hab ((hγ.of_le (by simp)).contMDiffOn)
  rw [geodesic_arcLength_eq_mul g hγ hgeo a b] at h
  exact h

end RicciFlow.Geometry

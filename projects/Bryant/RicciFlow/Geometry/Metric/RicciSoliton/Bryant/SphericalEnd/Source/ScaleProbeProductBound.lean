/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleObservation
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Cylinder
import DifferentialGeometry.Geometry.Metric.Cylinder.Line
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # Intrinsic cylindrical length bounds for the three-point test

Join the compact-link endpoints at constant speed by Hopf--Rinow
and interpolate the axial variable affinely on the same unit interval.
The speed squared of this competing product path is the sum of the
squared link distance and squared axial displacement.
-/
open Set MeasureTheory Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [finrank_euclideanSpace_fin]
  infer_instance

omit [NeZero n] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The axial projection from the actual cylinder metric is distance nonincreasing. -/
theorem abs_axial_sub_le_cylinderLength [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (x y : M × ℝ) :
    |x.2 - y.2| ≤ (riemannianEDistOf (I := (𝓡 n).prod 𝓘(ℝ, ℝ))
      (Metric.cylinderMetric g) x y).toReal := by
  have h : riemannianEDistOf (euclideanMetric (E := ℝ)) x.2 y.2 ≤
      riemannianEDistOf (Metric.cylinderMetric g) x y := by
    apply riemannianEDistOf_snd_le_prod
  have hreal := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ x y) h
  change (riemannianEDist 𝓘(ℝ, ℝ) x.2 y.2).toReal ≤ _ at hreal
  simpa only [← IsRiemannianManifold.out, ← dist_edist, Real.dist_eq] using hreal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Sharp upper bound for the actual Riemannian product length distance
on a compact connected link times the real line. -/
theorem cylinderLength_sq_le [CompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (x y : M × ℝ) :
    (riemannianEDistOf (I := (𝓡 n).prod 𝓘(ℝ, ℝ)) (Metric.cylinderMetric g) x y).toReal ^ 2 ≤
      (riemannianEDistOf (I := 𝓡 n) g x.1 y.1).toReal ^ 2 + (x.2 - y.2) ^ 2 := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 n) _
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  have hN : Riemannian.IsMetricNorm g := Riemannian.isMetricNorm_of_riemannianBundle g
  obtain ⟨v, hev, hlen⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing g hN x.1 y.1
  let γ := intrinsicGeodesic (I := 𝓡 n) g hN x.1 v
  let a := y.2 - x.2
  let h := fun t : ℝ => x.2 + a * t
  let η := fun t : ℝ => (γ t, h t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ :=
    contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn g hN x.1 v)
  have hax : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 h :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hη := hγ.prodMk hax
  have h' (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h t 1 = a := by
    have Hd : HasDerivAt h a t := by
      simpa [h] using ((hasDerivAt_id t).const_mul a).const_add x.2
    rw [mfderiv_eq_fderiv, Hd.hasFDerivAt.fderiv]
    change (1 : ℝ) * a = a
    exact one_mul _
  have hstart : η 0 = x := by simp [η, h, γ, intrinsicGeodesic_zero]
  have hend : η 1 = y := by
    apply Prod.ext
    · exact hev
    · simp [η, h, a]
  let B := g.inner x.1 v v + a ^ 2
  have hb : 0 ≤ B := add_nonneg (gInner_self_nonneg g _ _) (sq_nonneg _)
  have hspeed (t : ℝ) : (Metric.cylinderMetric g).inner (η t)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) η t 1)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) η t 1) = B := by
    dsimp only [η]
    rw [Metric.cylinderMetric_inner, mfderiv_prodMk (hγ.mdifferentiableAt (by simp))
      (hax.mdifferentiableAt (by simp))]
    change g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) +
      (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h t 1) *
      (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h t 1) = B
    rw [h', intrinsicGeodesic_speedSq_eq]
    ring
  have H := edistOf_le_metricPathELength (Metric.cylinderMetric g)
    (by norm_num : (0 : ℝ) ≤ 1) hη.contMDiffOn
  change riemannianEDistOf _ (η 0) (η 1) ≤ metricPathELength _ η 0 1 at H
  rw [hstart, hend, metricPathELength_eq] at H
  simp_rw [hspeed] at H
  simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one] at H
  have Hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at Hreal
  have Hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg Hreal 2
  rw [Real.sq_sqrt hb] at Hsq
  rw [riemannianEDistOf_eq_riemannianEDist g hN, ← hlen,
    Real.sq_sqrt (gInner_self_nonneg g _ _)]
  dsimp only [B, a] at Hsq
  nlinarith

/-- A metric realization of a compact cylinder with link diameter bounded by
`D` never sees the triangle window at `D`, for any sampling measure. -/
theorem measured_scaled_cylinder_triangleWindow_zero [CompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (D : ℝ≥0) (c : ℝ)
    (hD : ∀ x y, (riemannianEDistOf g x y).toReal ≤ D)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] (e : X → M × ℝ)
    (hd : ∀ x y, c * dist x y = (riemannianEDistOf (Metric.cylinderMetric g) (e x) (e y)).toReal)
    (μ : ProbabilityMeasure X) : tripleDistanceProbe (triangleWindowTest D) c μ = 0 := by
  apply tripleDistanceProbe_zero_of_no_pattern
  apply triangleWindowTest_zero_of_scaled_bounded_link D c (fun x => (e x).2)
  · intro x y
    rw [hd]
    apply abs_axial_sub_le_cylinderLength
  · intro x y
    rw [hd]
    exact (cylinderLength_sq_le g (e x) (e y)).trans
      (add_le_add (pow_le_pow_left₀ ENNReal.toReal_nonneg (hD _ _) 2) le_rfl)

/-- Sampling at unit multiplier in a product metric realization. -/
theorem measured_bounded_cylinder_triangleWindow_zero [CompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (D : ℝ≥0)
    (hD : ∀ x y, (riemannianEDistOf g x y).toReal ≤ D)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] (e : X → M × ℝ)
    (hd : ∀ x y, dist x y = (riemannianEDistOf (Metric.cylinderMetric g) (e x) (e y)).toReal)
    (μ : ProbabilityMeasure X) : tripleDistanceProbe (triangleWindowTest D) 1 μ = 0 := by
  exact measured_scaled_cylinder_triangleWindow_zero g D 1 hD e (by simpa using hd) μ

end
end BryantBlueprint.SphericalEnd

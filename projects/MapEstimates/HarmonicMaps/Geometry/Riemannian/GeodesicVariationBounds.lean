/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.JacobiEndpointBounds
import HarmonicMaps.Geometry.Riemannian.SectionalJacobiBounds
import DifferentialGeometry.Geometry.Comparison.Variation.GeodesicVariationJacobi
import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.Jets

/-!
# Endpoint and integrated energy bounds for actual geodesic variations

The transverse derivative of an actual smooth geodesic variation is an actual
Jacobi field. Its sectional curvature and central speed yield a weighted
two-endpoint norm estimate. The intrinsic-geodesic specialization derives
speed from the same initial vector.

Metric compatibility proves continuity of the actual quadratic field energy,
so compact-interval integrability is derived. The pointwise squared estimate
has factor 4; integration of the affine time weights gives factor 2. Parameter
translation retains the same field at any specified transverse parameter.
-/

section
noncomputable section
open Set Manifold Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual transverse derivative of a smooth geodesic variation is bounded
by its two actual endpoint derivatives, under a short curvature-speed bound. -/
theorem geodesic_variation_norm_le_two_endpoint_interpolation
    (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ → M)
    (hF : IsSmoothVariation (I := I) F)
    (hgeo : ∀ s : ℝ, IsGeodesic (I := I) g (F s))
    {K ell : ℝ} (hK : 0 ≤ K) (hell : 0 ≤ ell) (hshort : K * ell ≤ 1 / 2)
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Z W : TangentSpace I (F 0 t),
      LinearIndependent ℝ ![Z, W] →
      |sectionalCurvature (I := I) g (F 0 t) Z W| ≤ K ^ 2)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (F 0 t) (curveVelocity (I := I) (F 0) t)
        (curveVelocity (I := I) (F 0) t) ≤ ell ^ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (g.inner (F 0 t) (varFst (I := I) F 0 t) (varFst (I := I) F 0 t)) ≤
      2 * ((1 - t) * Real.sqrt
        (g.inner (F 0 0) (varFst (I := I) F 0 0) (varFst (I := I) F 0 0)) +
        t * Real.sqrt
        (g.inner (F 0 1) (varFst (I := I) F 0 1) (varFst (I := I) F 0 1))) := by
  have hcentral : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (F 0) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hcap : K ^ 2 * ell ^ 2 ≤ 1 / 2 := by
    have hnonneg : 0 ≤ K * ell := mul_nonneg hK hell
    have hsq := mul_self_le_mul_self hnonneg hshort
    nlinarith only [hsq]
  apply jacobi_norm_le_two_endpoint_interpolation g (F 0)
    (fun s => varFst (I := I) F 0 s) isOpen_univ (subset_univ _)
    ((hcentral.of_le (by norm_num)).contMDiffOn)
    (fun s _ => variationField_chartRep_differentiableAt (I := I) F hF s)
    (fun s _ => variationField_covDeriv_chartRep_differentiableAt (I := I) g F hF s)
    (fun s _ => isJacobiAlong_varFst_of_isGeodesic (I := I) g F hF hgeo s)
    (mul_nonneg (sq_nonneg K) (sq_nonneg ell)) hcap _ ht
  intro s hs Z
  have hb := DifferentialGeometry.Geometry.Riemannian.abs_riemannOp_inner_le_metric_product
    g (F 0 s) (sq_nonneg K) (hsec s hs) Z (curveVelocity (I := I) (F 0) s)
  calc
    _ ≤ K ^ 2 * (g.inner (F 0 s) Z Z *
        g.inner (F 0 s) (curveVelocity (I := I) (F 0) s)
          (curveVelocity (I := I) (F 0) s)) := hb
    _ ≤ K ^ 2 * (g.inner (F 0 s) Z Z * ell ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hspeed s hs)
          (DifferentialGeometry.metric_inner_self_nonneg g (F 0 s) Z)) (sq_nonneg K)
    _ = (K ^ 2 * ell ^ 2) * g.inner (F 0 s) Z Z := by ring

end DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The preceding bound for the same complete intrinsic geodesics selected by
actual initial points and velocities. Their speed is derived, not assumed. -/
theorem intrinsicGeodesic_variation_norm_le_two_endpoint_interpolation
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : ℝ → M) (u : ∀ s : ℝ, TangentSpace I (p s))
    (hF : IsSmoothVariation (I := I)
      (fun s => intrinsicGeodesic (I := I) g hEnorm (p s) (u s)))
    {K ell : ℝ} (hK : 0 ≤ K) (hell : 0 ≤ ell) (hshort : K * ell ≤ 1 / 2)
    (hinitial : g.inner (p 0) (u 0) (u 0) ≤ ell ^ 2)
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ Z W : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm (p 0) (u 0) t),
      LinearIndependent ℝ ![Z, W] →
      |DifferentialGeometry.Geometry.Riemannian.sectionalCurvature (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm (p 0) (u 0) t) Z W| ≤ K ^ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let F := fun s => intrinsicGeodesic (I := I) g hEnorm (p s) (u s)
    Real.sqrt (g.inner (F 0 t) (varFst (I := I) F 0 t) (varFst (I := I) F 0 t)) ≤
      2 * ((1 - t) * Real.sqrt
        (g.inner (F 0 0) (varFst (I := I) F 0 0) (varFst (I := I) F 0 0)) +
        t * Real.sqrt
        (g.inner (F 0 1) (varFst (I := I) F 0 1) (varFst (I := I) F 0 1))) := by
  apply geodesic_variation_norm_le_two_endpoint_interpolation g _ hF
    (fun s => intrinsicGeodesic_isGeodesic (I := I) g hEnorm (p s) (u s))
    hK hell hshort hsec _ ht
  intro s _
  exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm (p 0) (u 0) s).trans_le hinitial

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

end

section
noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Curvature

private theorem integral_affine_endpoint_majorant (a b : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, 4 * ((1 - t) * a + t * b)) = 2 * (a + b) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ t in (0 : ℝ)..1, 4 * a + t * (4 * (b - a)) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = 2 * (a + b) := by
      have hi₁ : IntervalIntegrable (fun _ : ℝ => 4 * a) volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hi₂ : IntervalIntegrable (fun t : ℝ => t * (4 * (b - a))) volume 0 1 :=
        (show Continuous (fun t : ℝ => t * (4 * (b - a))) by
          fun_prop).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hi₁ hi₂,
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        integral_id]
      simp only [sub_zero, one_smul, one_pow, zero_pow two_ne_zero]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space M] in
private theorem continuous_metric_variationField_sq
    (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ → M)
    (hF : IsSmoothVariation (I := I) F) :
    Continuous (fun t : ℝ => g.inner (F 0 t)
      (varFst (I := I) F 0 t) (varFst (I := I) F 0 t)) := by
  have hcentral : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (F 0) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (inner_deriv_at (I := I) (n := (8 : ℕ)) (by norm_num) g (F 0)
    (fun s => varFst (I := I) F 0 s) (fun s => varFst (I := I) F 0 s) t
    hcentral.contMDiffAt
    (variationField_chartRep_differentiableAt (I := I) F hF t)
    (variationField_chartRep_differentiableAt (I := I) F hF t)).continuousAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual transverse field of a short smooth geodesic variation has
integrated metric energy at most twice the sum of its endpoint energies.
Integrability follows from the actual smooth variation and metric compatibility;
it is not an additional premise. The pointwise square bound used in the proof
has factor 4 before the two affine time weights are integrated. -/
theorem geodesic_variation_integral_sq_le_two_endpoint_energy
    (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ → M)
    (hF : IsSmoothVariation (I := I) F)
    (hgeo : ∀ s : ℝ, IsGeodesic (I := I) g (F s))
    {K ell : ℝ} (hK : 0 ≤ K) (hell : 0 ≤ ell) (hshort : K * ell ≤ 1 / 2)
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Z W : TangentSpace I (F 0 t),
      LinearIndependent ℝ ![Z, W] →
      |sectionalCurvature (I := I) g (F 0 t) Z W| ≤ K ^ 2)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (F 0 t) (curveVelocity (I := I) (F 0) t)
        (curveVelocity (I := I) (F 0) t) ≤ ell ^ 2) :
    (∫ t in Icc (0 : ℝ) 1, g.inner (F 0 t)
      (varFst (I := I) F 0 t) (varFst (I := I) F 0 t)) ≤
      2 * (g.inner (F 0 0) (varFst (I := I) F 0 0) (varFst (I := I) F 0 0) +
        g.inner (F 0 1) (varFst (I := I) F 0 1) (varFst (I := I) F 0 1)) := by
  let e : ℝ → ℝ := fun t =>
    g.inner (F 0 t) (varFst (I := I) F 0 t) (varFst (I := I) F 0 t)
  have he_nonneg (t : ℝ) : 0 ≤ e t :=
    DifferentialGeometry.metric_inner_self_nonneg g (F 0 t) (varFst (I := I) F 0 t)
  have he_cont : Continuous e := continuous_metric_variationField_sq g F hF
  let a : ℝ := Real.sqrt (e 0)
  let b : ℝ := Real.sqrt (e 1)
  have ha : a ^ 2 = e 0 := Real.sq_sqrt (he_nonneg 0)
  have hb : b ^ 2 = e 1 := Real.sq_sqrt (he_nonneg 1)
  have hsquare (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      e t ≤ 4 * ((1 - t) * e 0 + t * e 1) := by
    have hn : Real.sqrt (e t) ≤ 2 * ((1 - t) * a + t * b) :=
      geodesic_variation_norm_le_two_endpoint_interpolation
        g F hF hgeo hK hell hshort hsec hspeed ht
    have hs := mul_self_le_mul_self (Real.sqrt_nonneg (e t)) hn
    have hvariance : ((1 - t) * a + t * b) ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 := by
      have hv : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
        mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (a - b))
      nlinarith only [hv]
    have hsq : e t ≤ 4 * (((1 - t) * a + t * b) ^ 2) := by
      nlinarith only [hs, Real.sq_sqrt (he_nonneg t)]
    calc
      e t ≤ 4 * (((1 - t) * a + t * b) ^ 2) := hsq
      _ ≤ 4 * ((1 - t) * a ^ 2 + t * b ^ 2) :=
        mul_le_mul_of_nonneg_left hvariance (by norm_num)
      _ = 4 * ((1 - t) * e 0 + t * e 1) := by rw [ha, hb]
  have hmajorant : Continuous (fun t : ℝ => 4 * ((1 - t) * e 0 + t * e 1)) := by
    fun_prop
  change (∫ t in Icc (0 : ℝ) 1, e t) ≤ 2 * (e 0 + e 1)
  calc
    _ ≤ ∫ t in Icc (0 : ℝ) 1, 4 * ((1 - t) * e 0 + t * e 1) :=
      setIntegral_mono_on he_cont.integrableOn_Icc hmajorant.integrableOn_Icc
        measurableSet_Icc hsquare
    _ = _ := integral_affine_endpoint_majorant (e 0) (e 1)

end DifferentialGeometry.Geometry.Riemannian.Variation

end
end

section
noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The integrated two-endpoint energy bound for the SAME actual transverse
field at any specified variation parameter. -/
theorem geodesic_variation_integral_sq_le_two_endpoint_energy_at
    (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ → M)
    (hF : IsSmoothVariation (I := I) F)
    (hgeo : ∀ s : ℝ, IsGeodesic (I := I) g (F s)) (s₀ : ℝ)
    {K ell : ℝ} (hK : 0 ≤ K) (hell : 0 ≤ ell) (hshort : K * ell ≤ 1 / 2)
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Z W : TangentSpace I (F s₀ t),
      LinearIndependent ℝ ![Z, W] →
      |sectionalCurvature (I := I) g (F s₀ t) Z W| ≤ K ^ 2)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (F s₀ t) (curveVelocity (I := I) (F s₀) t)
        (curveVelocity (I := I) (F s₀) t) ≤ ell ^ 2) :
    (∫ t in Icc (0 : ℝ) 1, g.inner (F s₀ t)
      (varFst (I := I) F s₀ t) (varFst (I := I) F s₀ t)) ≤
      2 * (g.inner (F s₀ 0) (varFst (I := I) F s₀ 0) (varFst (I := I) F s₀ 0) +
        g.inner (F s₀ 1) (varFst (I := I) F s₀ 1) (varFst (I := I) F s₀ 1)) := by
  let Fs : ℝ → ℝ → M := fun s t => F (s₀ + s) t
  have hFs : IsSmoothVariation (I := I) Fs := by
    exact hF.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hgeos : ∀ s : ℝ, IsGeodesic (I := I) g (Fs s) := fun s => hgeo (s₀ + s)
  have hsecs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Z W : TangentSpace I (Fs 0 t),
      LinearIndependent ℝ ![Z, W] →
      |sectionalCurvature (I := I) g (Fs 0 t) Z W| ≤ K ^ 2 := by
    dsimp only [Fs]
    rw [add_zero s₀]
    exact hsec
  have hspeeds : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (Fs 0 t) (curveVelocity (I := I) (Fs 0) t)
        (curveVelocity (I := I) (Fs 0) t) ≤ ell ^ 2 := by
    dsimp only [Fs]
    rw [add_zero s₀]
    exact hspeed
  have h := geodesic_variation_integral_sq_le_two_endpoint_energy
    g Fs hFs hgeos hK hell hshort hsecs hspeeds
  dsimp only [Fs] at h
  simp_rw [varFst_shift (I := I) F hF s₀] at h
  rw [add_zero s₀] at h
  exact h

end DifferentialGeometry.Geometry.Riemannian.Variation

end
end
